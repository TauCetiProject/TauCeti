/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Topology.Algebra.Group.ContinuousAut.Congr

/-!
# Transport of reductive Cartan data

A topological group isomorphism transports a Cartan involution and its matrix cover.
In particular a Lie group isomorphic to a real reductive one is real reductive
(`IsRealReductive.congr`). In finite dimensions the induced isomorphism of Lie algebras intertwines
the two differentials.

Compatible forms pull back along more general maps. Let `f : G' → G` be a continuous
homomorphism with injective differential which intertwines the Cartan involutions of data on
`G'` and `G`. The pullback along `df` of a compatible form on the Lie algebra of `G` is a
compatible form on that of `G'` (`ReductiveCartanDatum.comap`), and the inner product of the
new datum is the pullback of the old one. For an isomorphism `G ≃ₜ* G'` this transports the
full reductive Cartan datum (`ReductiveCartanDatum.congr`).

Conjugating a Cartan involution by `g` transports its compact subgroup by conjugation
and its negative eigenspace by `Ad g`. The new datum uses the old matrix group with
the covering pulled back along conjugation by `g⁻¹`. For a reductive Cartan datum the
compatible form is unchanged by its invariance under the whole group.

Conjugacy of involutions need not identify independently chosen models or forms.
Nevertheless, conjugacy under the identity component forces equality of the split
central parts of the two Cartan decompositions.

See A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Chapters VI §2
and VII §2 for Cartan involutions and reductive groups.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CartanInvolution

variable (C : CartanInvolution I G)

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  (e : G ≃ₜ* G')

/-- Transport a Cartan involution and its chosen model along a topological group isomorphism. -/
def congr : CartanInvolution I' G' where
  θ := ContinuousAut.congr e C.θ
  model := C.model.congr e
  map_θ x := by
    simp only [FiniteCartanMatrixModel.congr_π_apply, ContinuousAut.congr_apply_apply,
      ContinuousMulEquiv.symm_apply_apply]
    exact C.map_θ _
  θ_of_mem x hx := by
    rw [FiniteCartanMatrixModel.mem_congr_compactSubgroup] at hx
    simp only [ContinuousAut.congr_apply_apply, C.θ_of_mem _ hx,
      ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem congr_model : (C.congr I' e).model = C.model.congr e :=
  (rfl)

@[simp]
theorem congr_θ_apply (x : G') : (C.congr I' e).θ x = e (C.θ (e.symm x)) :=
  ContinuousAut.congr_apply_apply e C.θ x

@[simp]
theorem congr_refl : C.congr I (ContinuousMulEquiv.refl G) = C :=
  ext C.model.congr_refl

/-- Transport along a composite agrees with successive transports. -/
theorem congr_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners ℝ E'' H'')
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' ∞ G'']
    (e' : G' ≃ₜ* G'') :
    C.congr I'' (e.trans e') = (C.congr I' e).congr I'' e' :=
  ext (C.model.congr_trans e e')

/-- Transport carries the fixed subgroup onto the new fixed subgroup. -/
@[simp]
theorem congr_fixedSubgroup :
    (C.congr I' e).fixedSubgroup = C.fixedSubgroup.map e := by
  rw [fixedSubgroup_def, fixedSubgroup_def]
  refine (TauCeti.map_fixedSubgroup_eq e.toMulEquiv ?_).symm
  ext x
  simp [congr_θ_apply]

/-- The differential of the transported involution is conjugate by the induced Lie equivalence. -/
@[simp]
theorem congr_differential [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] :
    (C.congr I' e).differential = (e.lieEquiv I I').conj C.differential := by
  have hθ : (C.congr I' e).θ = (e.symm.trans C.θ).trans e :=
    ContinuousMulEquiv.ext fun x ↦ C.congr_θ_apply I' e x
  rw [differential, hθ, ContinuousMulEquiv.lieEquiv_trans (I' := I),
    ContinuousMulEquiv.lieEquiv_trans (I' := I), ← ContinuousMulEquiv.lieEquiv_symm]
  exact LieEquiv.ext fun X ↦ (LieEquiv.conj_apply _ _ X).symm

end Transport

section Intertwine

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {C} {C' : CartanInvolution I' G'} {f : G' →ₜ* G} (hf : ∀ x, f (C'.θ x) = C.θ (f x))
include hf

/-- If a continuous homomorphism intertwines two Cartan involutions, its differential intertwines
their differentials. -/
theorem lieMap_differential (X : LeftInvariantDerivation I' G') :
    f.lieMap (I' := I) (C'.differential X) = C.differential (f.lieMap X) := by
  have h : f.comp (.ofClass C'.θ) = (ContinuousMonoidHom.ofClass C.θ).comp f :=
    ContinuousMonoidHom.ext hf
  rw [differential, differential, ContinuousMulEquiv.lieEquiv_apply,
    ContinuousMulEquiv.lieEquiv_apply, ← LieHom.comp_apply, ← LieHom.comp_apply,
    ← ContinuousMonoidHom.lieMap_comp, ← ContinuousMonoidHom.lieMap_comp, h]

variable (hinj : Function.Injective (f.lieMap (I := I') (I' := I)))
include hinj

/-- Let `f` intertwine two Cartan involutions, with injective differential `df`. Then `df X` is in
`𝔭` exactly when `X` is in the `-1`-eigenspace of the source. -/
theorem lieMap_mem_cartanP_iff {X : LeftInvariantDerivation I' G'} :
    f.lieMap X ∈ C.differential.cartanP ↔ X ∈ C'.differential.cartanP := by
  rw [LieEquiv.mem_cartanP, LieEquiv.mem_cartanP, ← lieMap_differential hf, ← map_neg,
    hinj.eq_iff]

/-- Let `f` intertwine two Cartan involutions, with injective differential `df`. Then `df X` is in
`𝔨` exactly when `X` is in the fixed subalgebra of the source. -/
theorem lieMap_mem_fixedSubalgebra_iff {X : LeftInvariantDerivation I' G'} :
    f.lieMap X ∈ C.differential.toLieHom.fixedSubalgebra ↔
      X ∈ C'.differential.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra, LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom,
    LieEquiv.coe_toLieHom, ← lieMap_differential hf, hinj.eq_iff]

end Intertwine

/-- Transport a Cartan involution and its chosen global model by conjugation by `g`. -/
def conj (g : G) : CartanInvolution I G :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  C.congr I (ContinuousAut.conj g)

@[simp]
theorem conj_model (g : G) :
    have := topologicalGroup_of_lieGroup (G := G) I ∞
    (C.conj g).model = C.model.conj g :=
  (rfl)

@[simp]
theorem conj_θ_apply (g x : G) :
    (C.conj g).θ x = g * C.θ (g⁻¹ * x * g) * g⁻¹ := by
  simp only [conj, congr_θ_apply, ContinuousAut.conj_apply,
    ContinuousAut.conj_symm_apply]

@[simp]
theorem conj_one : C.conj 1 = C := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  apply ext
  rw [conj_model, FiniteCartanMatrixModel.conj_one]

/-- Conjugating twice transports the chosen cover by the product. -/
theorem conj_conj (g h : G) : (C.conj h).conj g = C.conj (g * h) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  apply ext
  rw [conj_model, conj_model, conj_model, FiniteCartanMatrixModel.conj_conj]

/-- The compact subgroup of the transported datum is `g K g⁻¹`. -/
@[simp]
theorem conj_fixedSubgroup (g : G) :
    (C.conj g).fixedSubgroup = C.fixedSubgroup.map (MulAut.conj g) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [conj, congr_fixedSubgroup, ← ContinuousAut.toMulEquiv_conj]
  rfl

variable [FiniteDimensional ℝ E]

/-- Conjugation of a Cartan involution differentiates to conjugation by `Ad g`. -/
@[simp]
theorem conj_differential (g : G) :
    (C.conj g).differential = (Ad (I := I) g).conj C.differential := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [conj, congr_differential, ContinuousAut.lieEquiv_conj]

/-- Involutions conjugate by an element of the identity component have the same
split central part. Only the involutions are compared, independently of their covers. -/
theorem cartanP_inf_center_eq_of_conj [IsTopologicalGroup G] {C' : CartanInvolution I G}
    {g : G} (hg : g ∈ Subgroup.connectedComponentOfOne G) (h : C'.θ = (C.conj g).θ) :
    C'.differential.cartanP ⊓ (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule =
      C.differential.cartanP ⊓ (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have hd : C'.differential = (C.conj g).differential :=
    congrArg (fun θ : G ≃ₜ* G ↦ θ.lieEquiv I I) h
  rw [hd, conj_differential]
  ext X
  rw [Submodule.mem_inf, Submodule.mem_inf]
  refine and_congr_left fun hX ↦ ?_
  have hfix := Ad_apply_eq_self_of_mem_connectedComponentOfOne (I := I) hg (Y := X) hX
  rw [LieEquiv.mem_cartanP, LieEquiv.mem_cartanP, LieEquiv.conj_apply,
    (LieEquiv.symm_apply_eq _).2 hfix.symm, ← LieEquiv.eq_symm_apply, map_neg,
    (LieEquiv.symm_apply_eq _).2 hfix.symm]

end CartanInvolution

/-- **Real reductivity only depends on the topological group**: a Lie group which is isomorphic, as
a topological group, to a real reductive Lie group is real reductive. -/
theorem IsRealReductive.congr {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (h : IsRealReductive I G) (e : G ≃ₜ* G') : IsRealReductive I' G' :=
  isRealReductive_iff_nonempty_cartanInvolution.2
    ((isRealReductive_iff_nonempty_cartanInvolution.1 h).map (·.congr I' e))

namespace ReductiveCartanDatum

variable [FiniteDimensional ℝ E] (D : ReductiveCartanDatum I G)

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  (C : CartanInvolution I' G') (f : G' →ₜ* G)
  (hinj : Function.Injective (f.lieMap (I := I') (I' := I)))
  (hf : ∀ x, f (C.θ x) = D.θ (f x))

/-- **The pullback of a compatible form.** Let `C` be a Cartan involution datum of `G'`, and let
`f : G' → G` be a continuous homomorphism with injective differential `df` which intertwines the
Cartan involutions of `C` and `D`. Then `C` with the form `(X, Y) ↦ B (df X, df Y)` is a reductive
Cartan datum. -/
def comap : ReductiveCartanDatum I' G' where
  toCartanInvolution := C
  form := D.form.compl₁₂ f.lieMap.toLinearMap f.lieMap.toLinearMap
  isSymm_form := ⟨fun X Y ↦ D.isSymm_form.eq (f.lieMap X) (f.lieMap Y)⟩
  form_Ad g X Y := by simp
  form_differential X Y := by
    simp [CartanInvolution.lieMap_differential hf]
  form_apply_self_neg_of_mem_fixedSubalgebra hX h0 :=
    D.form_apply_self_neg_of_mem_fixedSubalgebra
      ((CartanInvolution.lieMap_mem_fixedSubalgebra_iff hf hinj).2 hX)
      ((map_ne_zero_iff _ hinj).2 h0)
  form_apply_self_pos_of_mem_cartanP hX h0 :=
    D.form_apply_self_pos_of_mem_cartanP
      ((CartanInvolution.lieMap_mem_cartanP_iff hf hinj).2 hX) ((map_ne_zero_iff _ hinj).2 h0)

@[simp]
theorem comap_toCartanInvolution : (D.comap C f hinj hf).toCartanInvolution = C :=
  (rfl)

@[simp]
theorem comap_form_apply (X Y : LeftInvariantDerivation I' G') :
    (D.comap C f hinj hf).form X Y = D.form (f.lieMap X) (f.lieMap Y) :=
  (rfl)

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`.
/-- The inner product of the pullback of a reductive Cartan datum is the pullback of its inner
product. -/
@[simp high]
theorem comap_innerForm_apply (X Y : LeftInvariantDerivation I' G') :
    (D.comap C f hinj hf).innerForm X Y = D.innerForm (f.lieMap X) (f.lieMap Y) := by
  rw [innerForm_apply, innerForm_apply, comap_form_apply, comap_toCartanInvolution,
    CartanInvolution.lieMap_differential hf]

variable (I') in
/-- Transport a reductive Cartan datum along a topological group isomorphism. -/
def congr (e : G ≃ₜ* G') : ReductiveCartanDatum I' G' :=
  D.comap (D.toCartanInvolution.congr I' e) (.ofClass e.symm)
    (by
      intro X Y h
      apply (e.symm.lieEquiv I' I).injective
      rwa [LieEquiv.coe_toLieHom, ContinuousMulEquiv.lieEquiv_apply,
        ContinuousMulEquiv.lieEquiv_apply])
    fun x ↦ by simp

@[simp]
theorem congr_toCartanInvolution (e : G ≃ₜ* G') :
    (D.congr I' e).toCartanInvolution = D.toCartanInvolution.congr I' e :=
  (rfl)

/-- The form of the transported datum is the pullback of the form along the inverse of the
isomorphism of Lie algebras. -/
@[simp]
theorem congr_form_apply (e : G ≃ₜ* G') (X Y : LeftInvariantDerivation I' G') :
    (D.congr I' e).form X Y = D.form (e.symm.lieEquiv I' I X) (e.symm.lieEquiv I' I Y) := by
  rw [ContinuousMulEquiv.lieEquiv_apply, ContinuousMulEquiv.lieEquiv_apply]
  exact D.comap_form_apply ..

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`.
/-- The inner product of the transported datum is the pullback of the inner product along the
inverse of the isomorphism of Lie algebras. -/
@[simp high]
theorem congr_innerForm_apply (e : G ≃ₜ* G') (X Y : LeftInvariantDerivation I' G') :
    (D.congr I' e).innerForm X Y =
      D.innerForm (e.symm.lieEquiv I' I X) (e.symm.lieEquiv I' I Y) := by
  rw [ContinuousMulEquiv.lieEquiv_apply, ContinuousMulEquiv.lieEquiv_apply]
  exact D.comap_innerForm_apply ..

@[simp]
theorem congr_refl : D.congr I (ContinuousMulEquiv.refl G) = D := by
  refine ext (by simp) (LinearMap.ext₂ fun X Y ↦ ?_)
  rw [congr_form_apply, ← ContinuousMulEquiv.lieEquiv_symm, ContinuousMulEquiv.lieEquiv_refl,
    LieEquiv.refl_symm, LieEquiv.refl_apply, LieEquiv.refl_apply]

/-- Transport along a composite agrees with successive transports. -/
theorem congr_trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E'' H'')
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' ∞ G'']
    (e : G ≃ₜ* G') (e' : G' ≃ₜ* G'') :
    D.congr I'' (e.trans e') = (D.congr I' e).congr I'' e' := by
  refine ext (D.toCartanInvolution.congr_trans I' e I'' e') (LinearMap.ext₂ fun X Y ↦ ?_)
  simp only [congr_form_apply, ← ContinuousMulEquiv.lieEquiv_symm,
    ContinuousMulEquiv.lieEquiv_trans (I' := I'), LieEquiv.symm_trans, LieEquiv.trans_apply]

end Comap

/-- Transport the full reductive Cartan datum by conjugation. The form does not change
(`ReductiveCartanDatum.conj_form`), since it is invariant under `Ad`. -/
def conj (g : G) : ReductiveCartanDatum I G :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  D.congr I (ContinuousAut.conj g)

@[simp]
theorem conj_toCartanInvolution (g : G) :
    (D.conj g).toCartanInvolution = D.toCartanInvolution.conj g :=
  (rfl)

@[simp]
theorem conj_form (g : G) : (D.conj g).form = D.form := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  refine LinearMap.ext₂ fun X Y ↦ ?_
  rw [conj, congr_form_apply, ← ContinuousMulEquiv.lieEquiv_symm, ContinuousAut.lieEquiv_conj,
    ← D.form_Ad g, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`.
/-- The inner product of the conjugated datum is the pullback of the inner product by `Ad g⁻¹`. The
form does not change (`ReductiveCartanDatum.conj_form`), but the Cartan involution does. -/
@[simp high]
theorem conj_innerForm_apply (g : G) (X Y : LeftInvariantDerivation I G) :
    (D.conj g).innerForm X Y =
      D.innerForm (Ad (I := I) g⁻¹ X) (Ad (I := I) g⁻¹ Y) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [conj, congr_innerForm_apply, ← ContinuousMulEquiv.lieEquiv_symm,
    ContinuousAut.lieEquiv_conj, map_inv, LieEquiv.inv_eq_symm]

@[simp]
theorem conj_one : D.conj 1 = D := by
  apply ext <;> simp

/-- Two successive conjugations act by their product on the full datum. -/
theorem conj_conj (g h : G) : (D.conj h).conj g = D.conj (g * h) := by
  apply ext <;> simp [CartanInvolution.conj_conj]

end ReductiveCartanDatum

end TauCeti.Lie
