/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Induction of a character, as functions under left translation

Let `q : H →ₐc[R] K` be a morphism of Hopf algebras over a commutative ring `R`, with `H`
commutative and flat, and let `χ` be a group-like element of `K`. For `G = Spec H`, the subgroup
`B = Spec K` and the character `χ` of `B`, the comodule induced from `χ` is, by
`TauCeti.Comodule.inducedGroupLikeHom`, the comodule of functions `F` on `G` with
`F(b g) = χ(b) F(g)`, under right translation. Composing with inversion gives the functions

```text
f(g b) = χ(b)⁻¹ f(g),        (a • f)(g) = f(a⁻¹ g),
```

which is the usual description of the induced modules of a reductive group. This file makes that
identification at the level of comodules.

The functions `f` with `f(g b) = χ(b) f(g)` are the weight space of `χ` for the restriction to `K`
of the regular comodule, that is, the `f` with `∑ f₁ ⊗ q f₂ = f ⊗ χ`. Left translations commute
with right translations, so they form a subcomodule `GroupLike.rightWeightSubcomodule` of the left
regular comodule `TauCeti.Comodule.leftRegular`. The antipode exchanges it with
`GroupLike.leftWeightSubcomodule` of the inverse character, and it is an isomorphism of comodules
from the regular comodule to the left regular one because the antipode of a commutative Hopf
algebra is an involution.

The underlying submodule is `GroupLike.weightSpace` for the restricted comodule; when `q` is the
quotient by a Hopf ideal `I` it is `TauCeti.HopfIdeal.weightSpace I H χ`. No surjectivity of `q` is
assumed. Weights add under multiplication of functions
(`GroupLike.mul_mem_rightWeightSubcomodule`), so a product of `n` functions of weight `χ` has
weight `χ ^ n`.

For `q` the identity the induced comodule is the line spanned by `χ⁻¹`, on which `H` coacts
through `χ` (`GroupLike.mem_rightWeightSubcomodule_id_iff`,
`GroupLike.rightWeightSubcomodule_id_le_weightSubcomodule`). For the multiplicative group and the
character `t ↦ t³` this is the function `t ↦ t⁻³`, of weight `3` and not `-3`.

## Main declarations

* `GroupLike.rightWeightSubcomodule`: the functions with `f(g b) = χ(b) f(g)`, as a subcomodule of
  the left regular comodule.
* `GroupLike.mul_mem_rightWeightSubcomodule` and `GroupLike.pow_mem_rightWeightSubcomodule`:
  weights add under multiplication of functions.
* `GroupLike.antipode_mem_leftWeightSubcomodule_iff` and
  `GroupLike.antipode_mem_rightWeightSubcomodule_iff`: the antipode exchanges left and right weight
  functions of inverse characters.
* `TauCeti.Comodule.leftWeightAntipodeHom` and `TauCeti.Comodule.leftWeightAntipodeInv`: the
  antipode as mutually inverse comodule morphisms between the left weight functions of `χ` and the
  right weight functions of `χ⁻¹`.
* `TauCeti.Comodule.inducedGroupLikeLeftRegularHom` and
  `TauCeti.Comodule.inducedGroupLikeLeftRegularInv`: the mutually inverse comodule morphisms
  between the comodule induced from `χ` and the functions with `f(g b) = χ(b)⁻¹ f(g)`, given by
  `r ⊗ h ↦ r • S h` and `f ↦ 1 ⊗ S f`.
* `TauCeti.Comodule.counit_inducedGroupLikeLeftRegularHom`: evaluation at the identity is the
  counit.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and II.2.1.
* J. S. Milne, *Algebraic Groups* (2017), Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

universe u v w

variable {R : Type u} {H : Type v} {K : Type w}
variable [CommRing R] [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H]
variable [Semiring K] [HopfAlgebra R K]

namespace GroupLike

open TauCeti TauCeti.Comodule

/-- The antipode of a function `f` has left weight `ψ` exactly when `f` satisfies
`∑ f₁ ⊗ q f₂ = f ⊗ ψ⁻¹`, that is, `f(g b) = ψ(b)⁻¹ f(g)`. -/
theorem antipode_mem_leftWeightSubcomodule_iff {ψ : GroupLike R K} {q : H →ₐc[R] K} {f : H} :
    HopfAlgebra.antipode R f ∈ ψ.leftWeightSubcomodule q.toCoalgHom ↔
      (q.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul f) = f ⊗ₜ[R] ((ψ⁻¹ : GroupLike R K) : K)
    := by
  -- The antipode reverses the comultiplication and commutes with `q`.
  have key₁ (x : H ⊗[R] H) :
      (q.toCoalgHom : H →ₗ[R] K).rTensor H (TensorProduct.map (HopfAlgebra.antipode R)
        (HopfAlgebra.antipode R) (TensorProduct.comm R H H x)) =
      TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
        (TensorProduct.comm R H K ((q.toCoalgHom : H →ₗ[R] K).lTensor H x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [BialgHomClass.map_antipode]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key₂ (x : H ⊗[R] H) :
      (q.toCoalgHom : H →ₗ[R] K).lTensor H (TensorProduct.map (HopfAlgebra.antipode R)
        (HopfAlgebra.antipode R) (TensorProduct.comm R H H x)) =
      TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
        (TensorProduct.comm R K H ((q.toCoalgHom : H →ₗ[R] K).rTensor H x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [BialgHomClass.map_antipode]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [mem_leftWeightSubcomodule, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Apply the same computation to `S f` and use `S (S f) = f`.
    have h' := key₂ (Coalgebra.comul (HopfAlgebra.antipode R f))
    rw [← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
      TauCeti.HopfAlgebra.antipode_antipode,
      TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, h] at h'
    simpa using h'
  · rw [key₁, h]
    simp

omit [Module.Flat R H] in
/-- The left regular coaction maps the antipode image of a subcomodule of the regular comodule
into its tensor product with the Hopf algebra. -/
private theorem leftRegularCoact_antipode_mem_range (L : Subcomodule R H H) {c : H}
    (hc : c ∈ L) :
    leftRegularCoact R H (HopfAlgebra.antipode R c) ∈ LinearMap.range (TensorProduct.map
      (L.toSubmodule.map (HopfAlgebra.antipode R)).subtype (LinearMap.id : H →ₗ[R] H)) := by
  obtain ⟨x, hx⟩ : Coalgebra.comul c ∈ LinearMap.range (TensorProduct.map
      L.toSubmodule.subtype (LinearMap.id : H →ₗ[R] H)) := L.coact_mem hc
  -- The antipode restricts to a linear map from `L` onto its image.
  let S' : L.toSubmodule →ₗ[R] L.toSubmodule.map (HopfAlgebra.antipode R) :=
    (HopfAlgebra.antipode R).restrict fun _ h ↦ Submodule.mem_map_of_mem h
  have hS' : (L.toSubmodule.map (HopfAlgebra.antipode R)).subtype ∘ₗ S' =
      HopfAlgebra.antipode R ∘ₗ L.toSubmodule.subtype := rfl
  refine ⟨S'.rTensor H x, ?_⟩
  rw [leftRegularCoact_antipode, ← hx]
  simp only [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp, hS']

/-- The weight space of `χ` for the restriction of the regular comodule along `q` is the antipode
image of the functions of left weight `χ⁻¹`. -/
private theorem weightSpace_corestrict_eq_map_antipode (χ : GroupLike R K) (q : H →ₐc[R] K) :
    letI := Corestrict (M := H) q.toCoalgHom
    χ.weightSpace (M := H) =
      (χ⁻¹.leftWeightSubcomodule q.toCoalgHom).toSubmodule.map (HopfAlgebra.antipode R) := by
  let _ := Corestrict (M := H) q.toCoalgHom
  ext f
  rw [Submodule.mem_map, GroupLike.mem_weightSpace, corestrict_coact_apply,
    ← LinearMap.lTensor_def]
  constructor
  · intro h
    refine ⟨HopfAlgebra.antipode R f, ?_, TauCeti.HopfAlgebra.antipode_antipode (R := R) f⟩
    rw [Subcomodule.mem_toSubmodule, antipode_mem_leftWeightSubcomodule_iff, inv_inv]
    exact h
  · rintro ⟨c, hc, rfl⟩
    rw [Subcomodule.mem_toSubmodule, ← TauCeti.HopfAlgebra.antipode_antipode (R := R) c,
      antipode_mem_leftWeightSubcomodule_iff, inv_inv] at hc
    exact hc

/-- The left regular coaction maps the weight space of `χ` for the restriction of the regular
comodule along `q` into its tensor product with the Hopf algebra: left translations commute with
right translations. -/
private theorem leftRegularCoact_mem_range_weightSpace (χ : GroupLike R K) (q : H →ₐc[R] K)
    {f : H} (hf : f ∈ (letI := Corestrict (M := H) q.toCoalgHom; χ.weightSpace (M := H))) :
    leftRegularCoact R H f ∈ LinearMap.range (TensorProduct.map
      (letI := Corestrict (M := H) q.toCoalgHom; χ.weightSpace (M := H)).subtype
      (LinearMap.id : H →ₗ[R] H)) := by
  rw [weightSpace_corestrict_eq_map_antipode] at hf ⊢
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hf
  exact leftRegularCoact_antipode_mem_range _ hc

/-- The weight space of `χ` for right translation by the subgroup, as a subcomodule of the left
regular comodule. It consists of the `f` with `∑ f₁ ⊗ q f₂ = f ⊗ χ`
(`GroupLike.mem_rightWeightSubcomodule`): the functions with `f(g b) = χ(b) f(g)`, under left
translation `(a • f)(g) = f(a⁻¹ g)`. -/
noncomputable def rightWeightSubcomodule (χ : GroupLike R K) (q : H →ₐc[R] K) :
    letI := leftRegular R H
    Subcomodule R H H :=
  -- The weight space is taken for the regular comodule, so the restriction along `q` is
  -- selected before the left regular comodule.
  letI := Corestrict (M := H) q.toCoalgHom
  letI := leftRegular R H
  Subcomodule.ofSubmodule (χ.weightSpace (M := H)) fun _ hf ↦ by
    rw [leftRegular_coact]
    exact leftRegularCoact_mem_range_weightSpace χ q hf

/-- The underlying submodule of `rightWeightSubcomodule` is the weight space of `χ` for the
restriction of the regular comodule along `q`. -/
theorem rightWeightSubcomodule_toSubmodule (χ : GroupLike R K) (q : H →ₐc[R] K) :
    letI := Corestrict (M := H) q.toCoalgHom
    letI := leftRegular R H
    (χ.rightWeightSubcomodule q).toSubmodule = χ.weightSpace (M := H) :=
  (rfl)

/-- A function `f` has right weight `χ` exactly when `∑ f₁ ⊗ q f₂ = f ⊗ χ`. -/
theorem mem_rightWeightSubcomodule {χ : GroupLike R K} {q : H →ₐc[R] K} {f : H} :
    f ∈ χ.rightWeightSubcomodule q ↔
      (q.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul f) = f ⊗ₜ[R] (χ : K) := by
  let _ := Corestrict (M := H) q.toCoalgHom
  have h : f ∈ χ.rightWeightSubcomodule q ↔ f ∈ χ.weightSpace (M := H) := Iff.rfl
  rw [h, GroupLike.mem_weightSpace, corestrict_coact_apply, ← LinearMap.lTensor_def,
    instSelf_coact]
  rfl

/-- The antipode of a function `c` has right weight `χ` exactly when `c` has left weight
`χ⁻¹`. -/
theorem antipode_mem_rightWeightSubcomodule_iff {χ : GroupLike R K} {q : H →ₐc[R] K} {c : H} :
    HopfAlgebra.antipode R c ∈ χ.rightWeightSubcomodule q ↔
      c ∈ χ⁻¹.leftWeightSubcomodule q.toCoalgHom := by
  rw [mem_rightWeightSubcomodule, ← inv_inv χ, ← antipode_mem_leftWeightSubcomodule_iff,
    TauCeti.HopfAlgebra.antipode_antipode, inv_inv]

/-- The constant function `1` has trivial right weight. -/
theorem one_mem_rightWeightSubcomodule (q : H →ₐc[R] K) :
    (1 : H) ∈ (1 : GroupLike R K).rightWeightSubcomodule q := by
  rw [mem_rightWeightSubcomodule, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul]
  simp

/-- **Weights add under multiplication.** The product of functions of right weights `χ` and `ψ`
has right weight `χ * ψ`. -/
theorem mul_mem_rightWeightSubcomodule {χ ψ : GroupLike R K} {q : H →ₐc[R] K} {a b : H}
    (ha : a ∈ χ.rightWeightSubcomodule q) (hb : b ∈ ψ.rightWeightSubcomodule q) :
    a * b ∈ (χ * ψ).rightWeightSubcomodule q := by
  rw [mem_rightWeightSubcomodule] at ha hb ⊢
  -- `id ⊗ q` is multiplicative, and so is the comultiplication.
  have hmap (t : H ⊗[R] H) : (q.toCoalgHom : H →ₗ[R] K).lTensor H t =
      Algebra.TensorProduct.map (AlgHom.id R H) (q : H →ₐ[R] K) t := rfl
  rw [hmap] at ha hb ⊢
  rw [Bialgebra.comul_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, val_mul]

/-- The `n`th power of a function of right weight `χ` has right weight `χ ^ n`. -/
theorem pow_mem_rightWeightSubcomodule {χ : GroupLike R K} {q : H →ₐc[R] K} {a : H}
    (ha : a ∈ χ.rightWeightSubcomodule q) (n : ℕ) :
    a ^ n ∈ (χ ^ n).rightWeightSubcomodule q := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact one_mem_rightWeightSubcomodule q
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_rightWeightSubcomodule ih ha

/-- For the identity morphism the functions of right weight `χ` are the multiples of `χ`. -/
theorem mem_rightWeightSubcomodule_id_iff {χ : GroupLike R H} {f : H} :
    f ∈ χ.rightWeightSubcomodule (BialgHom.id R H) ↔ f ∈ Submodule.span R {(χ : H)} := by
  rw [mem_rightWeightSubcomodule, Submodule.mem_span_singleton]
  constructor
  · intro h
    -- Apply the counit to the first factor of `Δ f = f ⊗ χ`.
    refine ⟨Coalgebra.counit f, ?_⟩
    have h' := congrArg (fun t ↦ TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H t)) h
    simpa using h'.symm
  · rintro ⟨r, rfl⟩
    simp [TensorProduct.smul_tmul']

/-- For the identity morphism the functions of right weight `χ⁻¹` have weight `χ` in the left
regular comodule: the comodule induced from `χ` along the identity is the line spanned by `χ⁻¹`,
with coaction through `χ`. -/
theorem rightWeightSubcomodule_id_le_weightSubcomodule (χ : GroupLike R H) :
    letI := leftRegular R H
    χ⁻¹.rightWeightSubcomodule (BialgHom.id R H) ≤ χ.weightSubcomodule (M := H) := by
  let _ := leftRegular R H
  intro f hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (mem_rightWeightSubcomodule_id_iff.mp hf)
  rw [GroupLike.mem_weightSubcomodule, leftRegular_coact, map_smul,
    leftRegularCoact_of_isGroupLikeElem χ⁻¹.isGroupLikeElem_val, GroupLike.val_inv,
    TauCeti.HopfAlgebra.antipode_antipode, TensorProduct.smul_tmul']

end GroupLike

namespace TauCeti.Comodule

variable (χ : GroupLike R K) (q : H →ₐc[R] K)

/-- The antipode on a subcomodule of the regular comodule, as a comodule morphism to the left
regular comodule. -/
private noncomputable def antipodeToLeftRegular (L : Subcomodule R H H) :
    letI := leftRegular R H
    Hom R H L H :=
  have hL (c : L) : (SMulMemClass.subtype L).rTensor H (coact (R := R) (C := H) c) =
      Coalgebra.comul (c : H) := by
    rw [L.subtype_rTensor_coact c, instSelf_coact]
  letI := leftRegular R H
  { toLinearMap := HopfAlgebra.antipode R ∘ₗ SMulMemClass.subtype L
    map_coact := by
      ext c
      rw [LinearMap.comp_apply, LinearMap.comp_apply, leftRegular_coact, LinearMap.comp_apply,
        SMulMemClass.subtype_apply, leftRegularCoact_antipode, ← LinearMap.rTensor_def,
        LinearMap.rTensor_comp_apply, hL] }

/-- The antipode on a subcomodule of the left regular comodule, as a comodule morphism to the
regular comodule. -/
private noncomputable def antipodeOfLeftRegular
    (N : letI := leftRegular R H; Subcomodule R H H) : Hom R H N H where
  toLinearMap := HopfAlgebra.antipode R ∘ₗ SMulMemClass.subtype N
  map_coact := by
    ext n
    have hN : (SMulMemClass.subtype N).rTensor H (coact (R := R) (C := H) n) =
        leftRegularCoact R H (n : H) := by
      let _ := leftRegular R H
      rw [N.subtype_rTensor_coact n, leftRegular_coact]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, instSelf_coact, LinearMap.comp_apply,
      SMulMemClass.subtype_apply, comul_antipode_eq_rTensor_leftRegularCoact,
      ← LinearMap.rTensor_def, LinearMap.rTensor_comp_apply, hN]

/-- **The antipode exchanges left and right weight functions.** The antipode is a comodule
morphism from the functions with `F(b g) = χ(b) F(g)` under right translation to the functions
with `f(g b) = χ(b)⁻¹ f(g)` under left translation. -/
noncomputable def leftWeightAntipodeHom :
    Hom R H (χ.leftWeightSubcomodule q.toCoalgHom) (χ⁻¹.rightWeightSubcomodule q) :=
  letI := leftRegular R H
  (antipodeToLeftRegular (χ.leftWeightSubcomodule q.toCoalgHom)).codRestrict
    (χ⁻¹.rightWeightSubcomodule q) fun c ↦
      GroupLike.antipode_mem_rightWeightSubcomodule_iff.mpr (by rw [inv_inv]; exact c.property)

/-- The comparison `leftWeightAntipodeHom` is the antipode. -/
@[simp]
theorem coe_leftWeightAntipodeHom_apply (c : χ.leftWeightSubcomodule q.toCoalgHom) :
    (leftWeightAntipodeHom χ q c : H) = HopfAlgebra.antipode R (c : H) := by
  let _ := leftRegular R H
  exact Hom.codRestrict_apply ..

/-- The antipode, as a comodule morphism from the functions with `f(g b) = χ(b)⁻¹ f(g)` under
left translation to the functions with `F(b g) = χ(b) F(g)` under right translation. It is
inverse to `leftWeightAntipodeHom`. -/
noncomputable def leftWeightAntipodeInv :
    Hom R H (χ⁻¹.rightWeightSubcomodule q) (χ.leftWeightSubcomodule q.toCoalgHom) :=
  (antipodeOfLeftRegular (χ⁻¹.rightWeightSubcomodule q)).codRestrict
    (χ.leftWeightSubcomodule q.toCoalgHom) fun f ↦
      GroupLike.antipode_mem_leftWeightSubcomodule_iff.mpr
        (GroupLike.mem_rightWeightSubcomodule.mp f.property)

/-- The comparison `leftWeightAntipodeInv` is the antipode. -/
@[simp]
theorem coe_leftWeightAntipodeInv_apply (f : χ⁻¹.rightWeightSubcomodule q) :
    (leftWeightAntipodeInv χ q f : H) = HopfAlgebra.antipode R (f : H) :=
  Hom.codRestrict_apply ..

/-- The antipode comparisons are inverse to each other on the left weight functions. -/
@[simp]
theorem leftWeightAntipodeInv_leftWeightAntipodeHom
    (c : χ.leftWeightSubcomodule q.toCoalgHom) :
    leftWeightAntipodeInv χ q (leftWeightAntipodeHom χ q c) = c :=
  Subtype.ext <| by simp [TauCeti.HopfAlgebra.antipode_antipode]

/-- The antipode comparisons are inverse to each other on the right weight functions. -/
@[simp]
theorem leftWeightAntipodeHom_leftWeightAntipodeInv (f : χ⁻¹.rightWeightSubcomodule q) :
    leftWeightAntipodeHom χ q (leftWeightAntipodeInv χ q f) = f :=
  Subtype.ext <| by simp [TauCeti.HopfAlgebra.antipode_antipode]

/-- **Induction of a character, under left translation.** The comodule induced from the base
ring, on which `K` coacts through the group-like element `χ`, is the comodule of functions with
`f(g b) = χ(b)⁻¹ f(g)` under left translation. The morphism is `r ⊗ h ↦ r • S h`. -/
noncomputable def inducedGroupLikeLeftRegularHom :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Hom R H (induced q.toCoalgHom R) (χ⁻¹.rightWeightSubcomodule q) :=
  (leftWeightAntipodeHom χ q).comp (inducedGroupLikeHom q.toCoalgHom χ)

/-- The comparison `inducedGroupLikeLeftRegularHom` sends `r ⊗ h` to `r • S h`. -/
@[simp]
theorem coe_inducedGroupLikeLeftRegularHom_apply
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    (inducedGroupLikeLeftRegularHom χ q t : H) =
      HopfAlgebra.antipode R (TensorProduct.lid R H (t : R ⊗[R] H)) := by
  simp [inducedGroupLikeLeftRegularHom]

/-- The inverse comparison `f ↦ 1 ⊗ S f`, from the functions with `f(g b) = χ(b)⁻¹ f(g)` to the
comodule induced from the character `χ`. -/
noncomputable def inducedGroupLikeLeftRegularInv :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Hom R H (χ⁻¹.rightWeightSubcomodule q) (induced q.toCoalgHom R) :=
  (inducedGroupLikeInv q.toCoalgHom χ).comp (leftWeightAntipodeInv χ q)

/-- The comparison `inducedGroupLikeLeftRegularInv` sends `f` to `1 ⊗ S f`. -/
@[simp]
theorem coe_inducedGroupLikeLeftRegularInv_apply (f : χ⁻¹.rightWeightSubcomodule q) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    (inducedGroupLikeLeftRegularInv χ q f : R ⊗[R] H) =
      (1 : R) ⊗ₜ[R] HopfAlgebra.antipode R (f : H) := by
  simp [inducedGroupLikeLeftRegularInv]

/-- The two comparisons are inverse to each other on the induced comodule. -/
@[simp]
theorem inducedGroupLikeLeftRegularInv_inducedGroupLikeLeftRegularHom
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    inducedGroupLikeLeftRegularInv χ q (inducedGroupLikeLeftRegularHom χ q t) = t := by
  simp [inducedGroupLikeLeftRegularInv, inducedGroupLikeLeftRegularHom]

/-- The two comparisons are inverse to each other on the functions with
`f(g b) = χ(b)⁻¹ f(g)`. -/
@[simp]
theorem inducedGroupLikeLeftRegularHom_inducedGroupLikeLeftRegularInv
    (f : χ⁻¹.rightWeightSubcomodule q) :
    inducedGroupLikeLeftRegularHom χ q (inducedGroupLikeLeftRegularInv χ q f) = f := by
  simp [inducedGroupLikeLeftRegularInv, inducedGroupLikeLeftRegularHom]

/-- **Evaluation at the identity is the counit.** Under the identification of the comodule
induced from `χ` with the functions with `f(g b) = χ(b)⁻¹ f(g)`, the counit of Frobenius
reciprocity `inducedEval` is the counit of `H`. -/
theorem counit_inducedGroupLikeLeftRegularHom
    (t : letI := groupLike (R := R) (C := K) (M := R) χ; induced q.toCoalgHom R) :
    letI := groupLike (R := R) (C := K) (M := R) χ
    letI := Corestrict (M := induced q.toCoalgHom R) q.toCoalgHom
    Coalgebra.counit (R := R) (inducedGroupLikeLeftRegularHom χ q t : H) =
      inducedEval q.toCoalgHom t := by
  rw [← counit_inducedGroupLikeHom, coe_inducedGroupLikeLeftRegularHom_apply,
    HopfAlgebra.counit_antipode, coe_inducedGroupLikeHom_apply]

end TauCeti.Comodule
