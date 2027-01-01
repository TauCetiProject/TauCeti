/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Regularization
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Degree
import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic

/-!
# Elementary modifications of rational difference connections

Using the unified regularization predicate `RegularizesOn e s t` (forward modifications take
`t = s`; inverse modifications take `t = σ.hom '' s` or `{σ.hom b}` for a singleton), this file
establishes the singular-support, covering-relation, and degree consequences of elementary
modifications:

* At a simple zero (`E_a ⋖ A⁻¹((σ^* E)_a)`) or simple pole (`A⁻¹((σ^* E)_a) ⋖ E_a`), regularizing
  at `a` moves the singularity to `σ⁻¹ a` when `σ⁻¹ a` is nonsingular and changes the bundle degree
  by `±deg(a)` on a proper integral curve.
* Inversely regularizing at `b` modifies the lattice at `σ b`, moves the singularity from `b` to
  `σ b` when `σ b` is nonsingular, and reverses the degree change to `∓deg(σ b)`.
* Away from the modification support and its `σ⁻¹`-image, simple zeros and poles are preserved.
* On a Noetherian integral curve, arbitrary sets `s` disjoint from their successors can be
  regularized simultaneously in either direction, moving singularities in `s` to their
  predecessors or successors whenever those targets are nonsingular.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.7 and Remark 1.8 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory TopologicalSpace Submodule
open scoped AlgebraicGeometry Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}

section Helpers

variable {A B : RationalDifferenceConnection σ}
  {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}

/-- If a rational isomorphism regularizes a point whose source connection has nonzero
local index, then that point cannot be fixed by `σ` on a locally Noetherian integral scheme
at points of coheight at most one. -/
private theorem hom_apply_ne_of_lengthIndex_ne_zero [IsLocallyNoetherian X]
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B) {x : X}
    (hx : Order.coheight x ≤ 1)
    (hreg : modifiedLattice B.connectionIso x = B.bundle.localLattice x)
    (hne : (modifiedLattice A.connectionIso x).lengthIndex (A.bundle.localLattice x) ≠ 0) :
    σ.hom x ≠ x := by
  intro hfix
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx
  have hmap := Submodule.lengthIndex_map (A.frobeniusStalk_bijective x).injective
    (A.bundle.localLattice (σ.hom x)) (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x))
  have hsrc : (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x)).map (A.frobeniusStalk x) =
      modifiedLattice (WithRationalHom.fiberIso e) x :=
    SetLike.coe_injective (by
      rw [Submodule.map_coe, coe_frobeniusStalk]
      exact (modifiedLattice_connectionIso_eq_iff e x).mp hreg)
  rw [A.map_frobeniusStalk_localLattice x, hsrc, hfix] at hmap
  have hadd := Submodule.lengthIndex_add_lengthIndex X.functionField
    (modifiedLattice A.connectionIso x) (modifiedLattice (WithRationalHom.fiberIso e) x)
    (A.bundle.localLattice x)
  rw [hmap, ← Submodule.neg_lengthIndex, neg_add_cancel] at hadd
  exact hne hadd.symm

private theorem ne_genericPoint_of_hom_ne {a : X} (ha : σ.hom a ≠ a) : a ≠ genericPoint X := by
  rintro rfl
  exact ha (genericPoint_eq_of_isOpenImmersion σ.hom)

private theorem degree_sub_degree_eq_lengthIndex_mul_of_eq (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {s : Set X} {q : X} (he : RegularizesOn e s {q}) (hq : q ≠ genericPoint X) :
    degree k B.bundle - degree k A.bundle =
      (modifiedLattice (WithRationalHom.fiberIso e) q).lengthIndex (A.bundle.localLattice q) *
        (X ↘ Spec (.of k)).residueDegree q := by
  let p : CodimensionOnePoint X := ⟨q, (Scheme.coheight_eq_one_iff_ne_genericPoint hd).mpr hq⟩
  exact degree_sub_degree_eq_lengthIndex_mul_residueDegree (WithRationalHom.fiberIso e) k hd p
    fun x hx ↦ by
      rw [((regularizesOn_def e s {q}).mp he).1 x
        (Set.notMem_singleton_iff.mpr fun h ↦ hx (Subtype.ext h)), Submodule.lengthIndex_self]

/-- Away from the modification support and its `σ⁻¹`-image, a regularization preserves
simple zeros and poles. -/
theorem RegularizesOn.covBy_connectionIso_iff_of_notMem {s t : Set X} (he : RegularizesOn e s t)
    {x : X} (hx : x ∉ t) (hsucc : σ.hom x ∉ t) :
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      A.bundle.localLattice x ⋖ modifiedLattice A.connectionIso x) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x ⋖ A.bundle.localLattice x) :=
  let hoff := ((regularizesOn_def e s t).mp he).1
  A.covBy_connectionIso_iff_of_modifiedLattice_eq e (hoff x hx) (hoff _ hsucc)

end Helpers

/-! ### Forward elementary modifications -/

section Forward

variable {A B : RationalDifferenceConnection σ}
  {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}

/-- Regularizing a set whose successors lie outside it moves its singularities to their
predecessors, provided those predecessors were nonsingular. -/
theorem RegularizesOn.singularSupport_eq {s : Set X} (he : RegularizesOn e s s)
    (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hreg : ∀ a ∈ s, a ∈ A.singularSupport → σ.inv a ∉ A.singularSupport) :
    B.singularSupport = (A.singularSupport \ s) ∪ σ.inv '' (A.singularSupport ∩ s) := by
  have h := A.singularSupport_modify (WithRationalHom.fiberIso e) (S := s)
    (fun x _ hx ↦ by simpa only [Scheme.hom_inv_apply] using hreg (σ.hom x) hx.2 hx.1)
    (fun x hx ↦ he.modifiedLattice_eq_of_notMem hx (hs x hx))
    ((regularizesOn_def e s s).mp he).1
  rw [modify_fiberIso] at h
  rw [Set.image_eq_preimage_of_inverse (Scheme.inv_hom_apply σ) (Scheme.hom_inv_apply σ)]
  exact h

/-- Regularizing `a` when `σ⁻¹ a` is nonsingular moves the singularity from `a` to `σ⁻¹ a`. -/
theorem RegularizesOn.singularSupport_singleton (he : RegularizesOn e {a} {a})
    (ha : a ∈ A.singularSupport) (hreg : σ.inv a ∉ A.singularSupport) :
    B.singularSupport = insert (σ.inv a) (A.singularSupport \ {a}) := by
  have hne : σ.hom a ≠ a := fun h ↦
    hreg (by have := congrArg σ.inv h; rw [Scheme.hom_inv_apply] at this; exact this ▸ ha)
  rw [he.singularSupport_eq (by simpa using hne) (by simp [hreg]),
    Set.inter_singleton_of_mem ha, Set.image_singleton, Set.union_singleton]

private theorem RegularizesOn.covBy_apply_of_hom {s t : Set X} (he : RegularizesOn e s t) {b : X}
    (has : σ.hom b ∈ s) (hns : σ.hom (σ.hom b) ∉ t) (his : b ∉ t) (hreg : b ∉ A.singularSupport) :
    (A.bundle.localLattice (σ.hom b) ⋖ modifiedLattice A.connectionIso (σ.hom b) ↔
      B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b) ∧
    (modifiedLattice A.connectionIso (σ.hom b) ⋖ A.bundle.localLattice (σ.hom b) ↔
      modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b) := by
  have hreg' := (A.map_frobeniusStalk_localLattice b).trans
    ((A.notMem_singularSupport_iff_modifiedLattice_eq b).mp hreg)
  obtain ⟨h1, h2⟩ := A.covBy_connectionIso_iff_of_iso e b
  rw [((regularizesOn_def e s t).mp he).1 b his, he.modifiedLattice_eq_of_notMem has hns, ← hreg']
    at h1 h2
  exact ⟨(A.map_frobeniusStalk_covBy_iff b _ _).symm.trans h1.symm,
    (A.map_frobeniusStalk_covBy_iff b _ _).symm.trans h2.symm⟩

/-- If both neighbors of `a ∈ s` lie outside the modification support `t` and the predecessor
is nonsingular, regularizing `s` transports simple zeros and poles at `a` to its predecessor. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply_iff_of_notMem
    {s t : Set X} (he : RegularizesOn e s t) (ha : a ∈ s)
    (hsucc : σ.hom a ∉ t) (hpred : σ.inv a ∉ t) (hreg : σ.inv a ∉ A.singularSupport) :
    (A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ↔
      B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a)) ∧
    (modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a ↔
      modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a)) := by
  generalize hb : σ.inv a = b at hreg hpred ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb)
  subst hab
  exact he.covBy_apply_of_hom ha hsucc hpred hreg

/-- When every successor of `s` leaves `s`, regularizing `s` moves every simple zero and
simple pole in `s` with a nonsingular predecessor to its predecessor. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply_iff_of_forall_notMem
    {s : Set X} (he : RegularizesOn e s s) (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (ha : a ∈ s) (hreg : σ.inv a ∉ A.singularSupport) :
    (A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ↔
      B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a)) ∧
    (modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a ↔
      modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a)) := by
  have hpred : σ.inv a ∉ s := fun h ↦ hs (σ.inv a) h (by simpa only [Scheme.inv_hom_apply] using ha)
  exact he.covBy_connectionIso_inv_apply_iff_of_notMem ha (hs a ha) hpred hreg

/-- Regularizing a simple zero at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply (he : RegularizesOn e {a} {a})
    (hz : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a) := by
  have hne : σ.hom a ≠ a := fun h ↦
    hreg (by
      have := congrArg σ.inv h
      rw [Scheme.hom_inv_apply] at this
      exact this ▸ A.mem_singularSupport_of_covBy_modifiedLattice hz)
  exact (he.covBy_connectionIso_inv_apply_iff_of_forall_notMem
    (by simpa using hne) (Set.mem_singleton _) hreg).1.mp hz

/-- Regularizing a simple pole at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.connectionIso_covBy_inv_apply (he : RegularizesOn e {a} {a})
    (hp : modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a) := by
  have hne : σ.hom a ≠ a := fun h ↦
    hreg (by
      have := congrArg σ.inv h
      rw [Scheme.hom_inv_apply] at this
      exact this ▸ A.mem_singularSupport_of_modifiedLattice_covBy hp)
  exact (he.covBy_connectionIso_inv_apply_iff_of_forall_notMem
    (by simpa using hne) (Set.mem_singleton _) hreg).2.mp hp

/-- At a nonfixed point `a` of a proper integral curve, the degree change under regularizing
`a` is the signed index of the inverse image lattice relative to the original lattice, weighted
by the residue degree of `a`. -/
theorem RegularizesOn.degree_sub_degree_eq_lengthIndex_mul (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (he : RegularizesOn e {a} {a}) (ha : σ.hom a ≠ a) :
    degree k B.bundle - degree k A.bundle =
      (modifiedLattice A.connectionIso a).lengthIndex (A.bundle.localLattice a) *
        (X ↘ Spec (.of k)).residueDegree a := by
  rw [degree_sub_degree_eq_lengthIndex_mul_of_eq k hd he (ne_genericPoint_of_hom_ne ha),
    he.modifiedLattice_eq_of_notMem (Set.mem_singleton _) (Set.notMem_singleton_iff.mpr ha)]

/-- Regularizing a simple zero at `a` increases bundle degree by `deg a`. -/
theorem RegularizesOn.degree_sub_degree_eq_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (he : RegularizesOn e {a} {a})
    (hz : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a) :
    degree k B.bundle - degree k A.bundle = (X ↘ Spec (.of k)).residueDegree a := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h1 : (modifiedLattice A.connectionIso a).lengthIndex (A.bundle.localLattice a) = 1 :=
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hz).2
  have ha : σ.hom a ≠ a := hom_apply_ne_of_lengthIndex_ne_zero e
    (by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim a).trans hd)
    (((regularizesOn_def e {a} {a}).mp he).2 a (Set.mem_singleton a))
    (by rw [h1]; exact one_ne_zero)
  rw [he.degree_sub_degree_eq_lengthIndex_mul k hd ha, h1, one_mul]

/-- Regularizing a simple pole at `a` decreases bundle degree by `deg a`. -/
theorem RegularizesOn.degree_sub_degree_eq_neg_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (he : RegularizesOn e {a} {a})
    (hpole : modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a) :
    degree k B.bundle - degree k A.bundle = -((X ↘ Spec (.of k)).residueDegree a : ℤ) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h1 : (modifiedLattice A.connectionIso a).lengthIndex (A.bundle.localLattice a) = -1 := by
    rw [← Submodule.neg_lengthIndex, (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hpole).2]
  have ha : σ.hom a ≠ a := hom_apply_ne_of_lengthIndex_ne_zero e
    (by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim a).trans hd)
    (((regularizesOn_def e {a} {a}).mp he).2 a (Set.mem_singleton a))
    (by rw [h1]; exact neg_ne_zero.mpr one_ne_zero)
  rw [he.degree_sub_degree_eq_lengthIndex_mul k hd ha, h1, neg_one_mul]

end Forward

/-! ### Inverse elementary modifications -/

section Inverse

variable {A B C D : RationalDifferenceConnection σ}
  {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C} {s : Set X} {b : X}

/-- Inverse regularization on a set whose successors lie outside it moves the singularities
there to their successors, provided those successors were nonsingular. -/
theorem RegularizesOn.singularSupport_eq_of_image_hom
    (hf : RegularizesOn f s (σ.hom '' s)) (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hreg : ∀ b ∈ s, b ∈ B.singularSupport → σ.hom b ∉ B.singularSupport) :
    C.singularSupport = (B.singularSupport \ s) ∪ σ.hom '' (B.singularSupport ∩ s) := by
  obtain ⟨hoff', hreg'⟩ := (regularizesOn_def f s (σ.hom '' s)).mp hf
  have hoff (x : X) (hx : x ∉ s) := hoff' (σ.hom x)
    (fun h ↦ hx (σ.hom.isOpenEmbedding.injective.mem_set_image.mp h))
  ext x
  by_cases hx : x ∈ s
  · have hn := (C.notMem_singularSupport_iff_modifiedLattice_eq x).mpr (hreg' x hx)
    have hni : x ∉ σ.hom '' (B.singularSupport ∩ s) := by
      rintro ⟨y, hy, rfl⟩
      exact hs y hy.2 hx
    simp [hn, hx, hni]
  rw [← modify_fiberIso f, Set.mem_union, Set.mem_sdiff, and_iff_left hx]
  by_cases hi : x ∈ σ.hom '' s
  · obtain ⟨b, hb, rfl⟩ := hi
    have hbt : b ∉ σ.hom '' s := by
      rintro ⟨y, hy, rfl⟩
      exact hs y hy hb
    rw [σ.hom.isOpenEmbedding.injective.mem_set_image, Set.mem_inter_iff, and_iff_left hb]
    have he : modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) =
        B.bundle.localLattice (σ.hom b) ↔ b ∉ B.singularSupport := by
      rw [← (Submodule.map_injective_of_injective (B.frobeniusStalk_bijective b).injective).eq_iff,
        hf.map_modifiedLattice_apply_of_notMem hb hbt, map_frobeniusStalk_localLattice,
        notMem_singularSupport_iff_modifiedLattice_eq, eq_comm]
    by_cases h : b ∈ B.singularSupport
    · have hne := mt he.mp (not_not.mpr h)
      have hr := (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg b hb h)
      rw [← not_iff_not,
        notMem_singularSupport_modify_iff_modifiedLattice_eq_of_eq _ _ _ (hoff _ hx), hr]
      simp [hne, h]
    rw [mem_singularSupport_modify_iff_of_eq _ _ _ (he.mpr h) (hoff _ hx), or_iff_left h]
  rw [mem_singularSupport_modify_iff_of_eq _ _ _ (hoff' x hi) (hoff x hx),
    or_iff_left (fun h ↦ hi (Set.image_mono Set.inter_subset_right h))]

/-- Moving a singularity at `b` to a nonsingular successor leaves the rest of the
singular support unchanged. -/
theorem RegularizesOn.singularSupport_singleton_hom (hf : RegularizesOn f {b} {σ.hom b})
    (hb : b ∈ B.singularSupport) (hreg : σ.hom b ∉ B.singularSupport) :
    C.singularSupport = insert (σ.hom b) (B.singularSupport \ {b}) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ hb)
  have hf' : RegularizesOn f {b} (σ.hom '' {b}) := by simpa only [Set.image_singleton] using hf
  rw [hf'.singularSupport_eq_of_image_hom (by simpa using hne) (by simp [hreg]),
    Set.inter_singleton_of_mem hb, Set.image_singleton, Set.union_singleton]

/-- If every nonempty subset of `s` has a backward exit and every point of `σ⁻¹ '' s` is
nonsingular in the source, regularizing on `s` and then inversely regularizing on `σ⁻¹ '' s`
recovers the source up to a unique regular horizontal isomorphism. -/
theorem RegularizesOn.existsUnique_mapIso_of_regularizesOn_inv_image
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}
    (he : RegularizesOn e s s) (hf : RegularizesOn f (σ.inv '' s) s)
    (hreg : ∀ a ∈ s, σ.inv a ∉ A.singularSupport)
    (hexit : ∀ u ⊆ s, u.Nonempty → ∃ x ∈ u, σ.inv x ∉ u) :
    ∃! φ : A ≅ C, (toWithRationalHom σ).mapIso φ = e ≪≫ f := by
  have hsymm : RegularizesOn e.symm (σ.inv '' s) s := he.symm (by
    rintro _ ⟨a, ha, rfl⟩
    exact (A.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg a ha))
  have himg : s ⊆ σ.hom '' (σ.inv '' s) := by
    intro x hx
    exact ⟨σ.inv x, ⟨x, hx, rfl⟩, Scheme.inv_hom_apply σ x⟩
  simpa using hsymm.existsUnique_mapIso_of_subset_image_hom hf himg fun u hu hn ↦ by
    obtain ⟨y, hy, hpy⟩ := hexit (σ.hom '' u) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hu hz
      simpa only [Scheme.inv_hom_apply] using ha) (hn.image σ.hom)
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, hx, fun hix ↦ hpy ⟨σ.inv x, hix,
      (Scheme.inv_hom_apply σ x).trans (Scheme.hom_inv_apply σ x).symm⟩⟩

/-- If every nonempty subset of `s` has a forward exit and every point of `σ.hom '' s` is
nonsingular in the source, inversely regularizing on `s` and then regularizing on `σ.hom '' s`
recovers the source up to a unique regular horizontal isomorphism. -/
theorem RegularizesOn.existsUnique_mapIso_of_regularizesOn_hom_image
    {e : (toWithRationalHom σ).obj C ≅ (toWithRationalHom σ).obj D}
    (hf : RegularizesOn f s (σ.hom '' s)) (he : RegularizesOn e (σ.hom '' s) (σ.hom '' s))
    (hreg : ∀ b ∈ s, σ.hom b ∉ B.singularSupport)
    (hexit : ∀ u ⊆ s, u.Nonempty → ∃ x ∈ u, σ.hom x ∉ u) :
    ∃! φ : B ≅ D, (toWithRationalHom σ).mapIso φ = f ≪≫ e := by
  have hsymm : RegularizesOn f.symm (σ.hom '' s) (σ.hom '' s) := hf.symm (by
    rintro _ ⟨b, hb, rfl⟩
    exact (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg b hb))
  simpa using hsymm.existsUnique_mapIso_of_subset he Set.Subset.rfl fun u hu hn ↦ by
    obtain ⟨y, hy, hny⟩ := hexit (σ.inv '' u) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hu hz
      simpa only [Scheme.hom_inv_apply] using hb) (hn.image σ.inv)
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, hx, fun hox ↦ hny ⟨σ.hom x, hox,
      (Scheme.hom_inv_apply σ x).trans (Scheme.inv_hom_apply σ x).symm⟩⟩

/-- At a regularized point outside the modification support whose second successor also
lies outside `t` and whose successor is nonsingular, simple zeros and poles correspond in
both directions. -/
theorem RegularizesOn.covBy_connectionIso_apply_iff_of_notMem {t : Set X}
    (hf : RegularizesOn f s t) (hb : b ∈ s) (hbt : b ∉ t)
    (hsucc : σ.hom (σ.hom b) ∉ t) (hreg : σ.hom b ∉ B.singularSupport) :
    (B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b ↔
      C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b)) ∧
    (modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b ↔
      modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b)) := by
  obtain ⟨h₁, h₂⟩ := B.covBy_connectionIso_iff_of_iso f (σ.hom b)
  rw [((regularizesOn_def f s t).mp hf).1 _ hsucc, map_frobeniusStalk_localLattice,
    (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp hreg] at h₁ h₂
  rw [← hf.map_modifiedLattice_apply_of_notMem hb hbt, ← B.map_frobeniusStalk_localLattice b,
    map_frobeniusStalk_covBy_iff, map_frobeniusStalk_covBy_iff]
  exact ⟨h₁.symm, h₂.symm⟩

/-- When every successor of `s` leaves `s`, an inverse regularization on `s` transports
every simple zero and simple pole in `s` with a nonsingular successor to its successor. -/
theorem RegularizesOn.covBy_connectionIso_apply_iff_of_forall_notMem
    (hf : RegularizesOn f s (σ.hom '' s)) (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hb : b ∈ s) (hreg : σ.hom b ∉ B.singularSupport) :
    (B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b ↔
      C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b)) ∧
    (modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b ↔
      modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b)) := by
  have hbt : b ∉ σ.hom '' s := by
    rintro ⟨y, hy, rfl⟩
    exact hs y hy hb
  have hsucc : σ.hom (σ.hom b) ∉ σ.hom '' s := by
    rw [σ.hom.isOpenEmbedding.injective.mem_set_image]
    exact hs b hb
  exact hf.covBy_connectionIso_apply_iff_of_notMem hb hbt hsucc hreg

/-- An inverse modification at a simple zero `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem RegularizesOn.covBy_connectionIso_apply (hf : RegularizesOn f {b} {σ.hom b})
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b) := by
  have hne : σ.hom b ≠ b := fun h ↦
    hreg (h.symm ▸ B.mem_singularSupport_of_covBy_modifiedLattice hz)
  have hf' : RegularizesOn f {b} (σ.hom '' {b}) := by simpa only [Set.image_singleton] using hf
  exact (hf'.covBy_connectionIso_apply_iff_of_forall_notMem
    (by simpa using hne) (Set.mem_singleton _) hreg).1.mp hz

/-- An inverse modification at a simple pole `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem RegularizesOn.connectionIso_covBy_apply (hf : RegularizesOn f {b} {σ.hom b})
    (hp : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b) := by
  have hne : σ.hom b ≠ b := fun h ↦
    hreg (h.symm ▸ B.mem_singularSupport_of_modifiedLattice_covBy hp)
  have hf' : RegularizesOn f {b} (σ.hom '' {b}) := by simpa only [Set.image_singleton] using hf
  exact (hf'.covBy_connectionIso_apply_iff_of_forall_notMem
    (by simpa using hne) (Set.mem_singleton _) hreg).2.mp hp

/-- The inverse degree change at a nonfixed point `b` is the signed index of the original
lattice relative to the inverse image lattice, weighted by the successor's residue degree. -/
theorem RegularizesOn.degree_sub_degree_eq_lengthIndex_mul_of_hom (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : RegularizesOn f {b} {σ.hom b}) (hb : σ.hom b ≠ b) :
    degree k C.bundle - degree k B.bundle =
      (B.bundle.localLattice b).lengthIndex (modifiedLattice B.connectionIso b) *
        (X ↘ Spec (.of k)).residueDegree (σ.hom b) := by
  have hne : σ.hom b ≠ genericPoint X := fun h ↦
    hb (by
      have := congrArg σ.inv h
      rw [Scheme.hom_inv_apply, genericPoint_eq_of_isOpenImmersion σ.inv] at this
      exact h.trans this.symm)
  rw [degree_sub_degree_eq_lengthIndex_mul_of_eq k hd hf hne,
    ← Submodule.lengthIndex_map (B.frobeniusStalk_bijective b).injective,
    hf.map_modifiedLattice_apply_of_notMem (Set.mem_singleton _)
      (Set.notMem_singleton_iff.mpr hb.symm),
    B.map_frobeniusStalk_localLattice]

/-- An inverse modification at a simple zero `b` decreases degree by `deg (σ b)`. -/
theorem RegularizesOn.degree_sub_degree_eq_neg_residueDegree_of_covBy_hom (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : RegularizesOn f {b} {σ.hom b})
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b) :
    degree k C.bundle - degree k B.bundle = -((X ↘ Spec (.of k)).residueDegree (σ.hom b) : ℤ) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h1 : (B.bundle.localLattice b).lengthIndex (modifiedLattice B.connectionIso b) = -1 := by
    rw [← Submodule.neg_lengthIndex, (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hz).2]
  have hb : σ.hom b ≠ b := hom_apply_ne_of_lengthIndex_ne_zero f
    (by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim b).trans hd)
    (((regularizesOn_def f {b} {σ.hom b}).mp hf).2 b (Set.mem_singleton b)) (by
      rw [← Submodule.neg_lengthIndex, h1, neg_neg]
      exact one_ne_zero)
  rw [hf.degree_sub_degree_eq_lengthIndex_mul_of_hom k hd hb, h1, neg_one_mul]

/-- An inverse modification at a simple pole `b` increases degree by `deg (σ b)`. -/
theorem RegularizesOn.degree_sub_degree_eq_residueDegree_of_covBy_hom (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : RegularizesOn f {b} {σ.hom b})
    (hpole : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b) :
    degree k C.bundle - degree k B.bundle = (X ↘ Spec (.of k)).residueDegree (σ.hom b) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h1 : (B.bundle.localLattice b).lengthIndex (modifiedLattice B.connectionIso b) = 1 :=
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hpole).2
  have hb : σ.hom b ≠ b := hom_apply_ne_of_lengthIndex_ne_zero f
    (by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim b).trans hd)
    (((regularizesOn_def f {b} {σ.hom b}).mp hf).2 b (Set.mem_singleton b)) (by
      rw [← Submodule.neg_lengthIndex, h1]
      exact neg_ne_zero.mpr one_ne_zero)
  rw [hf.degree_sub_degree_eq_lengthIndex_mul_of_hom k hd hb, h1, one_mul]

end Inverse

/-! ### Simultaneous regularization on sets disjoint from their successors -/

/-- On a Noetherian integral curve, let `s` be any set whose successors lie outside `s`,
such that every singular point of `s` has a nonsingular predecessor. Then `s` can be
regularized (modifying only the finitely many singular points in `s`), and its singularities
move to their predecessors. -/
theorem exists_regularizesOn_of_forall_notMem [NoetherianSpace X]
    (A : RationalDifferenceConnection σ) (hX : topologicalKrullDim X ≤ 1) (s : Set X)
    (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hreg : ∀ a ∈ s, a ∈ A.singularSupport → σ.inv a ∉ A.singularSupport) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e s s ∧
      B.singularSupport = (A.singularSupport \ s) ∪ σ.inv '' (A.singularSupport ∩ s) := by
  have hfin : (A.singularSupport ∩ s).Finite :=
    (A.finite_singularSupport hX).subset Set.inter_subset_left
  obtain ⟨B, e, he₀⟩ := A.exists_regularizesOn hX (A.singularSupport ∩ s) hfin
    (fun u hu ⟨x, hx⟩ ↦ ⟨x, hx, fun h ↦ hs x (hu hx).2 (hu h).2⟩)
  have he : RegularizesOn e s s := by
    obtain ⟨hoff₀, hreg₀⟩ := (regularizesOn_def e _ _).mp he₀
    refine (regularizesOn_def e s s).mpr ⟨fun x hx ↦ hoff₀ x (fun h ↦ hx h.2), fun x hx ↦ ?_⟩
    by_cases hsing : x ∈ A.singularSupport
    · exact hreg₀ x ⟨hsing, hx⟩
    have hnot : x ∉ A.singularSupport ∩ s := fun h ↦ hsing h.1
    have hsucc : σ.hom x ∉ A.singularSupport ∩ s := fun h ↦ hs x hx h.2
    exact (he₀.modifiedLattice_connectionIso_eq_iff_of_notMem hnot hsucc).mpr
      ((A.notMem_singularSupport_iff_modifiedLattice_eq x).mp hsing)
  exact ⟨B, e, he, he.singularSupport_eq hs hreg⟩

/-- On a Noetherian integral curve, let `s` be any set whose successors lie outside `s`,
such that every singular point of `s` has a nonsingular successor. Then `s` can be inversely
regularized (modifying only the successors of the finitely many singular points in `s`), and
its singularities move to their successors. -/
theorem exists_regularizesOn_image_hom_of_forall_notMem [NoetherianSpace X]
    (B : RationalDifferenceConnection σ) (hX : topologicalKrullDim X ≤ 1) (s : Set X)
    (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hreg : ∀ b ∈ s, b ∈ B.singularSupport → σ.hom b ∉ B.singularSupport) :
    ∃ (C : RationalDifferenceConnection σ)
      (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C),
      RegularizesOn f s (σ.hom '' s) ∧
      C.singularSupport = (B.singularSupport \ s) ∪ σ.hom '' (B.singularSupport ∩ s) := by
  have hfin : (B.singularSupport ∩ s).Finite :=
    (B.finite_singularSupport hX).subset Set.inter_subset_left
  obtain ⟨C, f, hf₀⟩ := B.exists_regularizesOn_image_hom hX (B.singularSupport ∩ s) hfin
    (fun u hu ⟨x, hx⟩ ↦ ⟨x, hx, fun h ↦
      hs (σ.inv x) (hu h).2 (by simpa only [Scheme.inv_hom_apply] using (hu hx).2)⟩)
  have hf : RegularizesOn f s (σ.hom '' s) := by
    obtain ⟨hoff₀, hreg₀⟩ := (regularizesOn_def f _ _).mp hf₀
    refine (regularizesOn_def f s (σ.hom '' s)).mpr
      ⟨fun x hx ↦ hoff₀ x (fun h ↦ hx (Set.image_mono Set.inter_subset_right h)), fun x hx ↦ ?_⟩
    by_cases hsing : x ∈ B.singularSupport
    · exact hreg₀ x ⟨hsing, hx⟩
    have hnot : x ∉ σ.hom '' (B.singularSupport ∩ s) := by
      rintro ⟨y, hy, rfl⟩
      exact hs y hy.2 hx
    have hsucc : σ.hom x ∉ σ.hom '' (B.singularSupport ∩ s) := by
      rw [σ.hom.isOpenEmbedding.injective.mem_set_image]
      exact fun h ↦ hsing h.1
    exact (hf₀.modifiedLattice_connectionIso_eq_iff_of_notMem hnot hsucc).mpr
      ((B.notMem_singularSupport_iff_modifiedLattice_eq x).mp hsing)
  exact ⟨C, f, hf, hf.singularSupport_eq_of_image_hom hs hreg⟩

end RationalDifferenceConnection

end TauCeti.AlgebraicGeometry
