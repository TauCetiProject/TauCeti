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
by `±deg(a)` on a proper integral curve. At a nonfixed `b`, `InverseRegularizesAt` modifies
the lattice at `σ b` and reverses the degree change. It moves the singularity from `b` to
`σ b` when `σ b` is nonsingular. We also assemble finite compositions over sets disjoint
from their `σ⁻¹`-images.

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
  generalize hb : σ.inv a = b at hreg his ⊢
  have hab : a = σ.hom b := (Scheme.inv_hom_apply σ a).symm.trans (congrArg σ.hom hb)
  subst hab
  exact he.covBy_apply_of_hom ha hns his hreg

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
  simpa only [hoff x hx, hoff _ hsx, map_frobeniusStalk_localLattice] using
    A.covBy_connectionIso_iff_of_iso e x

private theorem RegularizesOn.degree_sub_degree_eq_lengthIndex_mul (k : Type u) [Field k]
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

/-- A rational horizontal isomorphism modifying only the lattice at `σ b` and making the target
connection regular and invertible at `b`. -/
def InverseRegularizesAt {B C : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (b : X) : Prop :=
  (∀ x ≠ σ.hom b, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
  modifiedLattice C.connectionIso b = C.bundle.localLattice b

/-- Unfolding characterization of `InverseRegularizesAt`. -/
theorem inverseRegularizesAt_def {B C : RationalDifferenceConnection σ}
    (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C) (b : X) :
    InverseRegularizesAt f b ↔
      (∀ x ≠ σ.hom b, modifiedLattice (WithRationalHom.fiberIso f) x = B.bundle.localLattice x) ∧
      modifiedLattice C.connectionIso b = C.bundle.localLattice b :=
  Iff.rfl

section Inverse

variable {A B C D : RationalDifferenceConnection σ}
  {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C} {b : X}

/-- If `σ⁻¹ a` is nonsingular for `A`, inverting a forward regularization at `a` gives
an inverse regularization at `σ⁻¹ a`. -/
theorem RegularizesOn.inverseRegularizesAt_symm
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}
    (he : RegularizesOn e {a}) (hreg : σ.inv a ∉ A.singularSupport) :
    InverseRegularizesAt e.symm (σ.inv a) := by
  refine ⟨fun x hx ↦ ?_, (A.notMem_singularSupport_iff_modifiedLattice_eq _).mp hreg⟩
  rw [WithRationalHom.fiberIso_symm, modifiedLattice_symm_eq_iff]
  exact ((regularizesOn_def e {a}).mp he).1 x (by simpa using hx)

/-- If `σ b` is nonsingular for `B`, inverting an inverse regularization at `b` gives
a forward regularization at `σ b`. -/
theorem InverseRegularizesAt.regularizesOn_symm (hf : InverseRegularizesAt f b)
    (hreg : σ.hom b ∉ B.singularSupport) : RegularizesOn f.symm {σ.hom b} := by
  refine (regularizesOn_def _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
  · rw [WithRationalHom.fiberIso_symm, modifiedLattice_symm_eq_iff]
    exact hf.1 x hx
  rintro x (rfl : x = σ.hom b)
  exact (B.notMem_singularSupport_iff_modifiedLattice_eq _).mp hreg

/-- An inverse modification moves a singularity at `b` to a nonsingular successor `σ b`
and leaves the rest of the singular support unchanged. -/
theorem InverseRegularizesAt.singularSupport_eq (hf : InverseRegularizesAt f b)
    (hb : b ∈ B.singularSupport) (hreg : σ.hom b ∉ B.singularSupport) :
    C.singularSupport = insert (σ.hom b) (B.singularSupport \ {b}) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ hb)
  have hc := (C.notMem_singularSupport_iff_modifiedLattice_eq b).mpr hf.2
  have hs := (hf.regularizesOn_symm hreg).singularSupport_of_disjoint
    (by rw [Set.image_singleton, Scheme.hom_inv_apply, Set.disjoint_singleton]; exact hne)
    (by simp [hc])
  have ht : σ.hom b ∈ C.singularSupport := by
    by_contra hn
    rw [Set.inter_singleton_eq_empty.mpr hn, Set.image_empty, Set.union_empty] at hs
    rw [hs] at hb
    exact hc hb.1
  rw [Set.inter_singleton_of_mem ht, Set.image_singleton, Scheme.hom_inv_apply,
    Set.union_singleton] at hs
  rw [hs]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

/-- Away from `b` and `σ b`, an inverse modification preserves simple zeros and poles. -/
theorem InverseRegularizesAt.covBy_connectionIso_iff_of_ne (hf : InverseRegularizesAt f b)
    {x : X} (hx : x ≠ b) (hx' : x ≠ σ.hom b) :
    (C.bundle.localLattice x ⋖ modifiedLattice C.connectionIso x ↔
      B.bundle.localLattice x ⋖ modifiedLattice B.connectionIso x) ∧
    (modifiedLattice C.connectionIso x ⋖ C.bundle.localLattice x ↔
      modifiedLattice B.connectionIso x ⋖ B.bundle.localLattice x) := by
  have hsx := σ.hom.isOpenEmbedding.injective.ne hx
  simpa only [hf.1 x hx', hf.1 _ hsx, map_frobeniusStalk_localLattice] using
    B.covBy_connectionIso_iff_of_iso f x

/-- On a Noetherian integral curve, any nonfixed `b` admits an inverse modification at `σ b`. -/
theorem exists_inverseRegularizesAt [NoetherianSpace X] (B : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (b : X) (hb : σ.hom b ≠ b) :
    ∃ (C : RationalDifferenceConnection σ)
      (f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C),
      InverseRegularizesAt f b := by
  obtain ⟨hfree, hfull⟩ := B.free_and_isFullLattice_comap_frobeniusStalk b
  obtain ⟨C, f, hon, hoff⟩ := B.exists_modifiedLattice_eq_of_isFullLattice hX (σ.hom b)
    ((B.bundle.localLattice b).comap (B.frobeniusStalk b))
  refine ⟨C, f, hoff, ?_⟩
  rw [modifiedLattice_connectionIso_eq_iff f b, hon, hoff _ hb.symm, Submodule.comap_coe,
    coe_frobeniusStalk, Set.image_preimage_eq _ B.frobenius_bijective.surjective]

private theorem InverseRegularizesAt.map_modifiedLattice (hf : InverseRegularizesAt f b)
    (hb : σ.hom b ≠ b) :
    (modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b)).map (B.frobeniusStalk b) =
      B.bundle.localLattice b := by
  apply SetLike.coe_injective
  rw [Submodule.map_coe, coe_frobeniusStalk, ← hf.1 b hb.symm]
  exact (modifiedLattice_connectionIso_eq_iff f b).mp hf.2

/-- At a nonfixed point an inverse modification replaces the successor lattice by
the Frobenius preimage of the local lattice. -/
theorem InverseRegularizesAt.mem_modifiedLattice_iff (hf : InverseRegularizesAt f b)
    (hb : σ.hom b ≠ b) (v : ((genericFiber X).obj B.bundle).obj) :
    v ∈ modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) ↔
      B.toFrobeniusModule.obj.frobenius v ∈ B.bundle.localLattice b := by
  have h := congrArg SetLike.coe (hf.map_modifiedLattice hb)
  rw [Submodule.map_coe, coe_frobeniusStalk] at h
  exact B.frobenius_bijective.injective.mem_set_image.symm.trans (Set.ext_iff.mp h _)

/-- Two inverse regularizations at the same nonfixed `b` are uniquely isomorphic over `B`. -/
theorem InverseRegularizesAt.existsUnique_mapIso
    {f₂ : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj D}
    (h₁ : InverseRegularizesAt f b) (h₂ : InverseRegularizesAt f₂ b) (hb : σ.hom b ≠ b) :
    ∃! φ : C ≅ D, (toWithRationalHom σ).mapIso φ = f.symm ≪≫ f₂ := by
  apply (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq f f₂).mpr
  intro x
  by_cases hx : x = σ.hom b
  · subst x
    exact Submodule.ext fun v ↦
      (h₁.mem_modifiedLattice_iff hb v).trans (h₂.mem_modifiedLattice_iff hb v).symm
  exact (h₁.1 x hx).trans (h₂.1 x hx).symm

/-- If `σ⁻¹ a` is nonsingular for `A`, regularization at a nonfixed `a` followed by an inverse
modification at `σ⁻¹ a` recovers `A` up to unique isomorphism over the given comparison. -/
theorem RegularizesOn.existsUnique_mapIso_of_inverseRegularizesAt
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B} {a : X}
    (he : RegularizesOn e {a}) (hf : InverseRegularizesAt f (σ.inv a))
    (hreg : σ.inv a ∉ A.singularSupport) (ha : σ.hom a ≠ a) :
    ∃! φ : A ≅ C, (toWithRationalHom σ).mapIso φ = e ≪≫ f := by
  simpa using (he.inverseRegularizesAt_symm hreg).existsUnique_mapIso hf
    (by
      rw [Scheme.inv_hom_apply]
      exact fun h ↦ ha ((congrArg σ.hom h).trans (Scheme.inv_hom_apply σ a)))

/-- If `σ b` is nonsingular for `B`, an inverse modification at a nonfixed `b` followed by
regularization at `σ b` recovers `B` up to unique isomorphism over the given comparison. -/
theorem InverseRegularizesAt.existsUnique_mapIso_of_regularizesOn
    {e : (toWithRationalHom σ).obj C ≅ (toWithRationalHom σ).obj D}
    (hf : InverseRegularizesAt f b) (he : RegularizesOn e {σ.hom b})
    (hreg : σ.hom b ∉ B.singularSupport) (hb : σ.hom b ≠ b) :
    ∃! φ : B ≅ D, (toWithRationalHom σ).mapIso φ = f ≪≫ e := by
  simpa using (hf.regularizesOn_symm hreg).existsUnique_mapIso_of_forall_notMem he
    (by simpa using σ.hom.isOpenEmbedding.injective.ne hb)

private theorem InverseRegularizesAt.covBy_apply_both (hf : InverseRegularizesAt f b)
    (hb : b ∈ B.singularSupport) (hreg : σ.hom b ∉ B.singularSupport) :
    (B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b ↔
      C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b)) ∧
    (modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b ↔
      modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b)) := by
  have hne : σ.hom b ≠ b := fun h ↦ hreg (h.symm ▸ hb)
  have h := (hf.regularizesOn_symm hreg).covBy_apply_of_hom (Set.mem_singleton _)
    (Set.notMem_singleton_iff.mpr (σ.hom.isOpenEmbedding.injective.ne hne))
    (Set.notMem_singleton_iff.mpr hne.symm)
    ((C.notMem_singularSupport_iff_modifiedLattice_eq b).mpr hf.2)
  exact ⟨h.1.symm, h.2.symm⟩

/-- An inverse modification at a simple zero `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem InverseRegularizesAt.covBy_connectionIso_apply (hf : InverseRegularizesAt f b)
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    C.bundle.localLattice (σ.hom b) ⋖ modifiedLattice C.connectionIso (σ.hom b) :=
  (hf.covBy_apply_both (mem_singularSupport_of_covBy (Or.inl hz)) hreg).1.mp hz

/-- An inverse modification at a simple pole `b` moves it to `σ b` if `σ b` is nonsingular. -/
theorem InverseRegularizesAt.connectionIso_covBy_apply (hf : InverseRegularizesAt f b)
    (hp : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hreg : σ.hom b ∉ B.singularSupport) :
    modifiedLattice C.connectionIso (σ.hom b) ⋖ C.bundle.localLattice (σ.hom b) :=
  (hf.covBy_apply_both (mem_singularSupport_of_covBy (Or.inr hp)) hreg).2.mp hp

private theorem InverseRegularizesAt.degree_sub_degree_eq_lengthIndex_mul (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesAt f b) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle =
      (modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b)).lengthIndex
        (B.bundle.localLattice (σ.hom b)) * (X ↘ Spec (.of k)).residueDegree p := by
  rw [degree_sub_degree_eq_lengthIndex_mul_residueDegree (WithRationalHom.fiberIso f) k hd p
    (fun x hx ↦ by rw [hf.1 x (by rw [← hp]; exact mt Subtype.ext hx), Submodule.lengthIndex_self]),
    hp]

/-- An inverse modification at a nonfixed simple zero `b` decreases degree by `deg (σ b)`. -/
theorem InverseRegularizesAt.degree_sub_degree_eq_neg_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesAt f b)
    (hz : B.bundle.localLattice b ⋖ modifiedLattice B.connectionIso b)
    (hb : σ.hom b ≠ b) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  have h : modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) ⋖
      B.bundle.localLattice (σ.hom b) := by
    rwa [← B.map_frobeniusStalk_covBy_iff b, hf.map_modifiedLattice hb,
      B.map_frobeniusStalk_localLattice]
  rw [hf.degree_sub_degree_eq_lengthIndex_mul k hd p hp, ← Submodule.neg_lengthIndex,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp h).2, neg_one_mul]

/-- An inverse modification at a nonfixed simple pole `b` increases degree by `deg (σ b)`. -/
theorem InverseRegularizesAt.degree_sub_degree_eq_residueDegree_of_covBy (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (hd : topologicalKrullDim X ≤ 1)
    (hf : InverseRegularizesAt f b)
    (hpole : modifiedLattice B.connectionIso b ⋖ B.bundle.localLattice b)
    (hb : σ.hom b ≠ b) (p : CodimensionOnePoint X) (hp : (p : X) = σ.hom b) :
    degree k C.bundle - degree k B.bundle = (X ↘ Spec (.of k)).residueDegree p := by
  have h : B.bundle.localLattice (σ.hom b) ⋖
      modifiedLattice (WithRationalHom.fiberIso f) (σ.hom b) := by
    rwa [← B.map_frobeniusStalk_covBy_iff b, hf.map_modifiedLattice hb,
      B.map_frobeniusStalk_localLattice]
  rw [hf.degree_sub_degree_eq_lengthIndex_mul k hd p hp,
    (Submodule.covBy_iff_le_and_lengthIndex_eq_one.mp h).2, one_mul]

end Inverse

/-! ### Finite disjoint compositions -/

/-- On a Noetherian integral curve, a finite set disjoint from its predecessors can be
regularized. Its singularities move to their predecessors if those are nonsingular. -/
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
