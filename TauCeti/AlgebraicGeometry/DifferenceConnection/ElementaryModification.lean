/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Regularization
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Degree

/-!
# Elementary modifications of rational difference connections

At a simple zero (`E_a ⋖ A⁻¹((σ^* E)_a)`) or simple pole (`A⁻¹((σ^* E)_a) ⋖ E_a`), regularizing
at `a` moves the singularity to `σ⁻¹ a` when `σ⁻¹ a` is nonsingular and changes the bundle degree
by `±deg(a)` on a proper integral curve. At a nonfixed `b`, `InverseRegularizesOn` on `{b}` modifies
the lattice at `σ b` and reverses the degree change. It moves the singularity from `b` to
`σ b` when `σ b` is nonsingular. We also regularize finite sets disjoint from their
`σ⁻¹`-images in one step and compute the resulting singular support when the predecessors
of the singular points are nonsingular.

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

private theorem mem_singularSupport_of_covBy {A : RationalDifferenceConnection σ} {a : X}
    (h : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ∨
      modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a) : a ∈ A.singularSupport :=
  (A.mem_singularSupport_iff_modifiedLattice_ne a).mpr (h.elim CovBy.ne' CovBy.ne)

/-! ### Forward elementary modifications -/

section Forward

variable {A B : RationalDifferenceConnection σ}
  {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}

/-- Regularizing a set disjoint from its predecessors moves its singularities to their
predecessors, provided those predecessors were nonsingular. -/
theorem RegularizesOn.singularSupport_of_disjoint {s : Set X} (he : RegularizesOn e s)
    (hdisj : Disjoint s (σ.inv '' s))
    (hreg : ∀ a ∈ s, a ∈ A.singularSupport → σ.inv a ∉ A.singularSupport) :
    B.singularSupport = (A.singularSupport \ s) ∪ σ.inv '' (A.singularSupport ∩ s) := by
  have hs := A.singularSupport_modify (WithRationalHom.fiberIso e) (S := s)
    (fun x _ hx ↦ by simpa only [Scheme.hom_inv_apply] using hreg (σ.hom x) hx.2 hx.1)
    (fun x hx ↦ he.modifiedLattice_eq_of_notMem hx fun h ↦
      Set.disjoint_left.mp hdisj hx ⟨σ.hom x, h, Scheme.hom_inv_apply σ x⟩)
    ((regularizesOn_def e s).mp he).1
  rw [modify_fiberIso] at hs
  rw [Set.image_eq_preimage_of_inverse (Scheme.inv_hom_apply σ) (Scheme.hom_inv_apply σ)]
  exact hs

private theorem disjoint_singleton_of_mem_singularSupport (ha : a ∈ A.singularSupport)
    (hreg : σ.inv a ∉ A.singularSupport) : Disjoint {a} (σ.inv '' {a}) := by
  rw [Set.image_singleton, Set.disjoint_singleton]
  exact fun h ↦ hreg (h ▸ ha)

/-- Regularizing `a` when `σ⁻¹ a` is nonsingular moves the singularity from `a` to `σ⁻¹ a`. -/
theorem RegularizesOn.singularSupport_singleton (he : RegularizesOn e {a})
    (ha : a ∈ A.singularSupport) (hreg : σ.inv a ∉ A.singularSupport) :
    B.singularSupport = insert (σ.inv a) (A.singularSupport \ {a}) := by
  rw [he.singularSupport_of_disjoint (disjoint_singleton_of_mem_singularSupport ha hreg)
    (by simp [hreg]),
    Set.inter_singleton_of_mem ha, Set.image_singleton, Set.union_singleton]

private theorem RegularizesOn.covBy_apply_of_hom {s : Set X} (he : RegularizesOn e s) {b : X}
    (has : σ.hom b ∈ s) (hns : σ.hom (σ.hom b) ∉ s) (his : b ∉ s) (hreg : b ∉ A.singularSupport) :
    (A.bundle.localLattice (σ.hom b) ⋖ modifiedLattice A.connectionIso (σ.hom b) ↔
      B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b) ∧
    (modifiedLattice A.connectionIso (σ.hom b) ⋖ A.bundle.localLattice (σ.hom b) ↔
      modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b) := by
  have hreg' := (A.map_frobeniusStalk_localLattice b).trans
    ((A.notMem_singularSupport_iff_modifiedLattice_eq b).mp hreg)
  obtain ⟨h1, h2⟩ := A.covBy_connectionIso_iff_of_iso e b
  rw [((regularizesOn_def e s).mp he).1 b his, he.modifiedLattice_eq_of_notMem has hns, ← hreg']
    at h1 h2
  exact ⟨(A.map_frobeniusStalk_covBy_iff b _ _).symm.trans h1.symm,
    (A.map_frobeniusStalk_covBy_iff b _ _).symm.trans h2.symm⟩

/-- If both neighbors of `a ∈ s` lie outside `s` and the predecessor is nonsingular,
regularizing `s` transports simple zeros and poles at `a` to its predecessor. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply_iff_of_notMem
    {s : Set X} (he : RegularizesOn e s) (ha : a ∈ s)
    (hsucc : σ.hom a ∉ s) (hpred : σ.inv a ∉ s) (hreg : σ.inv a ∉ A.singularSupport) :
    (A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ↔
      B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a)) ∧
    (modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a ↔
      modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a)) := by
  generalize hb : σ.inv a = b at hreg hpred ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb)
  subst hab
  exact he.covBy_apply_of_hom ha hsucc hpred hreg

/-- On `s` disjoint from `σ⁻¹(s)` with nonsingular predecessors, regularizing `s` moves every
simple zero and simple pole in `s` to `σ⁻¹(s)`. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply_iff_of_disjoint
    {s : Set X} (he : RegularizesOn e s) (hdisj : Disjoint s (σ.inv '' s))
    (ha : a ∈ s) (hreg : σ.inv a ∉ A.singularSupport) :
    (A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a ↔
      B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a)) ∧
    (modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a ↔
      modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a)) := by
  have hns : σ.hom a ∉ s := fun h ↦
    Set.disjoint_left.mp hdisj ha ⟨σ.hom a, h, Scheme.hom_inv_apply σ a⟩
  have his : σ.inv a ∉ s := fun h ↦ Set.disjoint_right.mp hdisj ⟨a, ha, rfl⟩ h
  exact he.covBy_connectionIso_inv_apply_iff_of_notMem ha hns his hreg

/-- Regularizing a simple zero at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.covBy_connectionIso_inv_apply (he : RegularizesOn e {a})
    (hz : A.bundle.localLattice a ⋖ modifiedLattice A.connectionIso a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    B.bundle.localLattice (σ.inv a) ⋖ modifiedLattice B.connectionIso (σ.inv a) := by
  have hd := disjoint_singleton_of_mem_singularSupport
    (mem_singularSupport_of_covBy (Or.inl hz)) hreg
  exact (he.covBy_connectionIso_inv_apply_iff_of_disjoint hd (Set.mem_singleton _) hreg).1.mp hz

/-- Regularizing a simple pole at `a` with nonsingular `σ⁻¹ a` moves it to `σ⁻¹ a`. -/
theorem RegularizesOn.connectionIso_covBy_inv_apply (he : RegularizesOn e {a})
    (hp : modifiedLattice A.connectionIso a ⋖ A.bundle.localLattice a)
    (hreg : σ.inv a ∉ A.singularSupport) :
    modifiedLattice B.connectionIso (σ.inv a) ⋖ B.bundle.localLattice (σ.inv a) := by
  have hd := disjoint_singleton_of_mem_singularSupport
    (mem_singularSupport_of_covBy (Or.inr hp)) hreg
  exact (he.covBy_connectionIso_inv_apply_iff_of_disjoint hd (Set.mem_singleton _) hreg).2.mp hp

/-- Away from `s` and `σ⁻¹(s)`, a regularization on `s` preserves simple zeros and poles. -/
theorem RegularizesOn.covBy_connectionIso_iff_of_notMem {s : Set X} (he : RegularizesOn e s)
    {x : X} (hx : x ∉ s) (hx' : x ∉ σ.inv '' s) :
    (B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x ↔
      A.bundle.localLattice x ⋖ modifiedLattice A.connectionIso x) ∧
    (modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x ⋖ A.bundle.localLattice x) := by
  have hsx : σ.hom x ∉ s := fun h ↦ hx' ⟨σ.hom x, h, Scheme.hom_inv_apply σ x⟩
  have hoff := ((regularizesOn_def e s).mp he).1
  exact A.covBy_connectionIso_iff_of_modifiedLattice_eq e (hoff x hx) (hoff _ hsx)

/-- At a nonfixed codimension-one point the degree change is the signed index of
the inverse image lattice relative to the original lattice, weighted by the residue degree. -/
theorem RegularizesOn.degree_sub_degree_eq_lengthIndex_mul (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X)) :
    degree k B.bundle - degree k A.bundle =
      (modifiedLattice A.connectionIso (p : X)).lengthIndex (A.bundle.localLattice (p : X)) *
        (X ↘ Spec (.of k)).residueDegree p := by
  rw [degree_sub_degree_eq_lengthIndex_mul_residueDegree (WithRationalHom.fiberIso e) k hd p
    (fun x hx ↦ by
      rw [((regularizesOn_def e {(p : X)}).mp he).1 x
        (Set.notMem_singleton_iff.mpr (mt Subtype.ext hx)), Submodule.lengthIndex_self]),
    he.modifiedLattice_eq_of_notMem (Set.mem_singleton _) (Set.notMem_singleton_iff.mpr hp)]

/-- Regularizing a simple zero at a nonfixed `p` increases bundle degree by `deg p`. -/
theorem RegularizesOn.degree_sub_degree_eq_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X))
    (hz : A.bundle.localLattice (p : X) ⋖ modifiedLattice A.connectionIso (p : X)) :
    degree k B.bundle - degree k A.bundle = (X ↘ Spec (.of k)).residueDegree p := by
  rw [he.degree_sub_degree_eq_lengthIndex_mul k hd hp,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hz).2, one_mul]

/-- Regularizing a simple pole at a nonfixed `p` decreases bundle degree by `deg p`. -/
theorem RegularizesOn.degree_sub_degree_eq_neg_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    {p : CodimensionOnePoint X} (he : RegularizesOn e {(p : X)}) (hp : σ.hom (p : X) ≠ (p : X))
    (hpole : modifiedLattice A.connectionIso (p : X) ⋖ A.bundle.localLattice (p : X)) :
    degree k B.bundle - degree k A.bundle = -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  rw [he.degree_sub_degree_eq_lengthIndex_mul k hd hp, ← Submodule.neg_lengthIndex,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hpole).2, neg_one_mul]

end Forward

/-! ### Inverse elementary modifications -/

/-- A rational horizontal isomorphism changing lattices only on `σ(s)` and making the
target connection regular and invertible on `s`. -/
def InverseRegularizesOn {B C : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (s : Set X) : Prop :=
  (∀ x ∉ σ.hom '' s, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
  ∀ x ∈ s, modifiedLattice C.connectionIso x = C.bundle.localLattice x

section Inverse

variable {A B C D : RationalDifferenceConnection σ}
  {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C} {s : Set X} {b : X}

/-- An inverse regularization preserves lattices off the successors and makes the
target connection regular and invertible at the given points. -/
theorem inverseRegularizesOn_def
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (s : Set X) :
    InverseRegularizesOn f s ↔
      (∀ x ∉ σ.hom '' s, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
      ∀ x ∈ s, modifiedLattice C.connectionIso x = C.bundle.localLattice x :=
  Iff.rfl

/-- The identity is an inverse regularization exactly where the connection is nonsingular. -/
@[simp] theorem inverseRegularizesOn_refl_iff :
    InverseRegularizesOn (Iso.refl ((toWithRationalHom σ).obj B)) s ↔
      ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x := by
  simp only [inverseRegularizesOn_def, WithRationalHom.fiberIso_refl, modifiedLattice_refl,
    implies_true, true_and]

/-- When every successor lies outside `s`, the Frobenius preimages on the successors
and the original lattices elsewhere characterize inverse regularization. -/
theorem inverseRegularizesOn_iff_of_forall_notMem (hs : ∀ x ∈ s, σ.hom x ∉ s) :
    InverseRegularizesOn f s ↔
      (∀ x ∉ σ.hom '' s, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
      ∀ x ∈ s, modifiedLattice (WithRationalHom.fiberIso f) (σ.hom x) =
        (B.bundle.localLattice x).comap (B.frobeniusStalk x) := by
  rw [inverseRegularizesOn_def]
  refine and_congr_right fun hoff ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [modifiedLattice_connectionIso_eq_iff_eq_comap f, hoff x (by
    rintro ⟨y, hy, rfl⟩
    exact hs y hy hx)]

/-- At a point whose predecessor is outside `s`, the successor lattice is the
Frobenius preimage of the original lattice. -/
theorem InverseRegularizesOn.modifiedLattice_eq_of_notMem (hf : InverseRegularizesOn f s)
    (hb : b ∈ s) (hpred : b ∉ σ.hom '' s) :
    modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) =
      (B.bundle.localLattice b).comap (B.frobeniusStalk b) := by
  rw [← hf.1 b hpred]
  exact (modifiedLattice_connectionIso_eq_iff_eq_comap f b).mp (hf.2 b hb)

/-- Frobenius carries the modified successor lattice onto the unchanged lattice at `b`. -/
theorem InverseRegularizesOn.map_modifiedLattice (hf : InverseRegularizesOn f s)
    (hb : b ∈ s) (hpred : b ∉ σ.hom '' s) :
    (modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b)).map (B.frobeniusStalk b) =
      B.bundle.localLattice b := by
  rw [hf.modifiedLattice_eq_of_notMem hb hpred,
    Submodule.map_comap_eq_of_surjective (B.frobeniusStalk_bijective b).surjective]

/-- Membership in the modified successor lattice is tested by Frobenius at `b`
when its predecessor is outside the set. -/
theorem InverseRegularizesOn.mem_modifiedLattice_iff (hf : InverseRegularizesOn f s)
    (hb : b ∈ s) (hpred : b ∉ σ.hom '' s) (v : ((genericFiber X).obj B.bundle).obj) :
    v ∈ modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) ↔
      B.toFrobeniusModule.obj.frobenius v ∈ B.bundle.localLattice b := by
  rw [hf.modifiedLattice_eq_of_notMem hb hpred, Submodule.mem_comap, coe_frobeniusStalk]

/-- On a Noetherian integral curve, any nonfixed `b` admits an inverse modification at `σ b`. -/
theorem exists_inverseRegularizesOn_singleton [NoetherianSpace X]
    (B : RationalDifferenceConnection σ) (hX : topologicalKrullDim X ≤ 1) (b : X)
    (hb : σ.hom b ≠ b) :
    ∃ (C : RationalDifferenceConnection σ)
      (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C),
      InverseRegularizesOn f {b} := by
  obtain ⟨C, f, hon, hoff⟩ := B.exists_modifiedLattice_eq_of_isFullLattice hX (σ.hom b)
    ((B.bundle.localLattice b).comap (B.frobeniusStalk b))
  refine ⟨C, f, (inverseRegularizesOn_iff_of_forall_notMem (by simpa using hb)).mpr ?_⟩
  simpa only [Set.image_singleton, Set.mem_singleton_iff, forall_eq] using And.intro hoff hon

/-- Inverting a regularization gives an inverse regularization on the predecessors
if they were nonsingular in the source. -/
theorem RegularizesOn.inverseRegularizesOn_symm
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}
    (he : RegularizesOn e s) (hreg : ∀ a ∈ s, σ.inv a ∉ A.singularSupport) :
    InverseRegularizesOn e.symm (σ.inv '' s) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [WithRationalHom.fiberIso_symm, modifiedLattice_symm_eq_iff]
    exact ((regularizesOn_def e s).mp he).1 x fun h ↦
      hx ⟨σ.inv x, ⟨x, h, rfl⟩, Scheme.inv_hom_apply σ x⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (A.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg a ha)

/-- Inverting an inverse regularization gives a regularization on the successors
if they were nonsingular in the source. -/
theorem InverseRegularizesOn.regularizesOn_symm (hf : InverseRegularizesOn f s)
    (hreg : ∀ b ∈ s, σ.hom b ∉ B.singularSupport) : RegularizesOn f.symm (σ.hom '' s) := by
  refine (regularizesOn_def _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
  · rw [WithRationalHom.fiberIso_symm, modifiedLattice_symm_eq_iff]
    exact hf.1 x hx
  rintro _ ⟨b, hb, rfl⟩
  exact (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg b hb)

/-- Inverse regularization on a set disjoint from its successors moves the singularities
there to their successors, provided those successors were nonsingular. -/
theorem InverseRegularizesOn.singularSupport_eq (hf : InverseRegularizesOn f s)
    (hs : ∀ x ∈ s, σ.hom x ∉ s)
    (hreg : ∀ b ∈ s, b ∈ B.singularSupport → σ.hom b ∉ B.singularSupport) :
    C.singularSupport = (B.singularSupport \ s) ∪ σ.hom '' (B.singularSupport ∩ s) := by
  have hoff (x : X) (hx : x ∉ s) := hf.1 (σ.hom x)
    (fun h ↦ hx (σ.hom.isOpenEmbedding.injective.mem_set_image.mp h))
  ext x
  by_cases hx : x ∈ s
  · have hn := (C.notMem_singularSupport_iff_modifiedLattice_eq x).mpr (hf.2 x hx)
    have hni : x ∉ σ.hom '' (B.singularSupport ∩ s) := by
      rintro ⟨y, hy, rfl⟩
      exact hs y hy.2 hx
    simp [hn, hx, hni]
  rw [← modify_fiberIso f, Set.mem_union, Set.mem_sdiff, and_iff_left hx]
  by_cases hi : x ∈ σ.hom '' s
  · obtain ⟨b, hb, rfl⟩ := hi
    have hpred : b ∉ σ.hom '' s := by
      rintro ⟨y, hy, rfl⟩
      exact hs y hy hb
    rw [σ.hom.isOpenEmbedding.injective.mem_set_image, Set.mem_inter_iff,
      and_iff_left hb]
    have he : modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) =
        B.bundle.localLattice (σ.hom b) ↔ b ∉ B.singularSupport := by
      rw [← (Submodule.map_injective_of_injective (B.frobeniusStalk_bijective b).injective).eq_iff,
        hf.map_modifiedLattice hb hpred, map_frobeniusStalk_localLattice,
        notMem_singularSupport_iff_modifiedLattice_eq, eq_comm]
    by_cases h : b ∈ B.singularSupport
    · have hne := mt he.mp (not_not.mpr h)
      have hr := (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp (hreg b hb h)
      rw [← not_iff_not,
        notMem_singularSupport_modify_iff_modifiedLattice_eq_of_eq _ _ _ (hoff _ hx), hr]
      simp [hne, h]
    rw [mem_singularSupport_modify_iff_of_eq _ _ _ (he.mpr h) (hoff _ hx), or_iff_left h]
  rw [mem_singularSupport_modify_iff_of_eq _ _ _ (hf.1 x hi) (hoff x hx),
    or_iff_left (fun h ↦ hi (Set.image_mono Set.inter_subset_right h))]

/-- Moving a singularity at `b` to a nonsingular successor leaves the rest of the
singular support unchanged. -/
theorem InverseRegularizesOn.singularSupport_singleton (hf : InverseRegularizesOn f {b})
    (hb : b ∈ B.singularSupport) (hreg : σ.hom b ∉ B.singularSupport) :
    C.singularSupport = insert (σ.hom b) (B.singularSupport \ {b}) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ hb)
  rw [hf.singularSupport_eq (by simpa using hne) (by simp [hreg]),
    Set.inter_singleton_of_mem hb, Set.image_singleton, Set.union_singleton]

/-- Away from the set and its successors, an inverse modification preserves simple
zeros and poles. -/
theorem InverseRegularizesOn.covBy_connectionIso_iff_of_notMem (hf : InverseRegularizesOn f s)
    {x : X} (hx : x ∉ s) (hx' : x ∉ σ.hom '' s) :
    (C.bundle.localLattice x ⋖ modifiedLattice C.connectionIso x ↔
      B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x) ∧
    (modifiedLattice C.connectionIso x ⋖ C.bundle.localLattice x ↔
      modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x) :=
  B.covBy_connectionIso_iff_of_modifiedLattice_eq f (hf.1 x hx') (hf.1 _ fun h ↦
    hx (σ.hom.isOpenEmbedding.injective.mem_set_image.mp h))

/-- If each successor leaves the set, inverse regularization is unique over the source. -/
theorem InverseRegularizesOn.existsUnique_mapIso
    {f₂ : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj D}
    (h₁ : InverseRegularizesOn f s) (h₂ : InverseRegularizesOn f₂ s)
    (hs : ∀ x ∈ s, σ.hom x ∉ s) :
    ∃! φ : C ≅ D, (toWithRationalHom σ).mapIso φ = f.symm ≪≫ f₂ := by
  apply (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq f f₂).mpr
  intro x
  by_cases hx : x ∈ σ.hom '' s
  · obtain ⟨b, hb, rfl⟩ := hx
    exact ((inverseRegularizesOn_iff_of_forall_notMem hs).mp h₁).2 b hb |>.trans
      (((inverseRegularizesOn_iff_of_forall_notMem hs).mp h₂).2 b hb).symm
  exact (h₁.1 x hx).trans (h₂.1 x hx).symm

/-- For a set disjoint from its successors with nonsingular predecessors, regularizing
then inversely regularizing at the predecessors recovers the source up to unique comparison. -/
theorem RegularizesOn.existsUnique_mapIso_of_inverseRegularizesOn
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}
    (he : RegularizesOn e s) (hf : InverseRegularizesOn f (σ.inv '' s))
    (hreg : ∀ a ∈ s, σ.inv a ∉ A.singularSupport) (hs : ∀ a ∈ s, σ.hom a ∉ s) :
    ∃! φ : A ≅ C, (toWithRationalHom σ).mapIso φ = e ≪≫ f := by
  simpa using (he.inverseRegularizesOn_symm hreg).existsUnique_mapIso hf (by
    rintro _ ⟨a, ha, rfl⟩
    rw [Scheme.inv_hom_apply, Set.mem_image_iff_of_inverse
      (Scheme.inv_hom_apply σ) (Scheme.hom_inv_apply σ)]
    exact hs a ha)

/-- For a set disjoint from its nonsingular successors, inversely regularizing then
regularizing at the successors recovers the source up to unique comparison. -/
theorem InverseRegularizesOn.existsUnique_mapIso_of_regularizesOn
    {e : (toWithRationalHom σ).obj C ≅ (toWithRationalHom σ).obj D}
    (hf : InverseRegularizesOn f s) (he : RegularizesOn e (σ.hom '' s))
    (hreg : ∀ b ∈ s, σ.hom b ∉ B.singularSupport) (hs : ∀ b ∈ s, σ.hom b ∉ s) :
    ∃! φ : B ≅ D, (toWithRationalHom σ).mapIso φ = f ≪≫ e := by
  simpa using (hf.regularizesOn_symm hreg).existsUnique_mapIso_of_forall_notMem he (by
    rintro _ ⟨b, hb, rfl⟩
    rw [σ.hom.isOpenEmbedding.injective.mem_set_image]
    exact hs b hb)

/-- At a point of inverse regularization with both neighbors outside the set and a
nonsingular successor, simple zeros and poles correspond in both directions. -/
theorem InverseRegularizesOn.covBy_connectionIso_apply_iff (hf : InverseRegularizesOn f s)
    (hb : b ∈ s) (hpred : b ∉ σ.hom '' s) (hsucc : σ.hom b ∉ s)
    (hreg : σ.hom b ∉ B.singularSupport) :
    (B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b ↔
      C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b)) ∧
    (modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b ↔
      modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b)) := by
  have hn : σ.hom (σ.hom b) ∉ σ.hom '' s := by
    rwa [σ.hom.isOpenEmbedding.injective.mem_set_image]
  obtain ⟨h₁, h₂⟩ := B.covBy_connectionIso_iff_of_iso f (σ.hom b)
  rw [hf.1 _ hn, map_frobeniusStalk_localLattice,
    (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp hreg] at h₁ h₂
  rw [← hf.map_modifiedLattice hb hpred, ← B.map_frobeniusStalk_localLattice b,
    map_frobeniusStalk_covBy_iff, map_frobeniusStalk_covBy_iff]
  exact ⟨h₁.symm, h₂.symm⟩

/-- An inverse modification at a simple zero `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem InverseRegularizesOn.covBy_connectionIso_apply (hf : InverseRegularizesOn f {b})
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b) := by
  have hne : σ.hom b ≠ b := fun h ↦
    hreg (h.symm ▸ mem_singularSupport_of_covBy (Or.inl hz))
  exact (hf.covBy_connectionIso_apply_iff (Set.mem_singleton _) (by simp [Ne.symm hne])
    hne hreg).1.mp hz

/-- An inverse modification at a simple pole `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem InverseRegularizesOn.connectionIso_covBy_apply (hf : InverseRegularizesOn f {b})
    (hp : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b) := by
  have hne : σ.hom b ≠ b := fun h ↦
    hreg (h.symm ▸ mem_singularSupport_of_covBy (Or.inr hp))
  exact (hf.covBy_connectionIso_apply_iff (Set.mem_singleton _) (by simp [Ne.symm hne])
    hne hreg).2.mp hp

/-- The inverse degree change at a nonfixed point is the signed index of the original
lattice relative to the inverse image lattice, weighted by the successor's residue degree. -/
theorem InverseRegularizesOn.degree_sub_degree_eq_lengthIndex_mul (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesOn f {b}) (hb : σ.hom b ≠ b)
    (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle =
      (B.bundle.localLattice b).lengthIndex (modifiedLattice B.connectionIso b) *
        (X ↘ Spec (.of k)).residueDegree p := by
  have hoff := hf.1
  rw [Set.image_singleton, ← hp] at hoff
  rw [degree_sub_degree_eq_lengthIndex_mul_residueDegree (WithRationalHom.fiberIso f) k hd p
    (fun x hx ↦ by
      rw [hoff x (Set.notMem_singleton_iff.mpr (mt Subtype.ext hx)), Submodule.lengthIndex_self]),
    hp, ← Submodule.lengthIndex_map (B.frobeniusStalk_bijective b).injective,
    hf.map_modifiedLattice (Set.mem_singleton _) (by simp [Ne.symm hb]),
    B.map_frobeniusStalk_localLattice]

/-- An inverse modification at a nonfixed simple zero `b` decreases degree by `deg (σ b)`. -/
theorem InverseRegularizesOn.degree_sub_degree_eq_neg_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesOn f {b})
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hb : σ.hom b ≠ b) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  rw [hf.degree_sub_degree_eq_lengthIndex_mul k hd hb p hp, ← Submodule.neg_lengthIndex,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hz).2, neg_one_mul]

/-- An inverse modification at a nonfixed simple pole `b` increases degree by `deg (σ b)`. -/
theorem InverseRegularizesOn.degree_sub_degree_eq_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesOn f {b})
    (hpole : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hb : σ.hom b ≠ b) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = (X ↘ Spec (.of k)).residueDegree p := by
  rw [hf.degree_sub_degree_eq_lengthIndex_mul k hd hb p hp,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp hpole).2, one_mul]

end Inverse

/-! ### Regularizing finite disjoint sets -/

/-- On a Noetherian integral curve, let `s` be finite and disjoint from its predecessors,
with every singular point of `s` having a nonsingular predecessor. Then `s` can be regularized
and its singularities move to their predecessors. -/
theorem exists_regularizesOn_of_disjoint [NoetherianSpace X] (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (s : Finset X)
    (hdisj : Disjoint (s : Set X) (σ.inv '' (s : Set X)))
    (hreg : ∀ a ∈ s, a ∈ A.singularSupport → σ.inv a ∉ A.singularSupport) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e (s : Set X) ∧
      B.singularSupport = (A.singularSupport \ (s : Set X)) ∪
        σ.inv '' (A.singularSupport ∩ (s : Set X)) := by
  have hno_succ : ∀ x ∈ (s : Set X), σ.hom x ∉ (s : Set X) := fun x hx hsx ↦
    Set.disjoint_left.mp hdisj hx ⟨σ.hom x, hsx, Scheme.hom_inv_apply σ x⟩
  obtain ⟨B, e, he⟩ := A.exists_regularizesOn hX (s : Set X) s.finite_toSet
    (fun t ht ⟨x, hx⟩ ↦ ⟨x, hx, fun h ↦ hno_succ x (ht hx) (ht h)⟩)
  exact ⟨B, e, he, he.singularSupport_of_disjoint hdisj hreg⟩

end RationalDifferenceConnection

end TauCeti.AlgebraicGeometry
