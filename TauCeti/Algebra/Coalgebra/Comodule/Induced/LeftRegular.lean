/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Induction of a character, as functions under left translation

Let `q : H →ₐc[R] K` be a morphism of Hopf algebras over a commutative ring `R`, with `H`
commutative and flat, and let `χ` be a group-like element of `K`. When `K` is commutative too, `q`
is a morphism of affine group schemes from `B = Spec K` to `G = Spec H`, through which `B` acts on
`G` by translations, and `χ` is a character of `B`; when moreover `q` is surjective, `B` is a
closed subgroup scheme of `G`. Writing `b g` and `g b` for the translates of `g` by the image of
`b`, the comodule induced from `χ` is, by `TauCeti.Comodule.inducedGroupLikeHom`, the comodule of
functions `F` on `G` with `F(b g) = χ(b) F(g)`, under right translation. Composing with inversion
gives the functions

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
algebra is an involution (`TauCeti.Comodule.Hom.antipodeToLeftRegular`,
`TauCeti.Comodule.Hom.antipodeOfLeftRegular`).

The underlying submodule is `GroupLike.weightSpace` for the restricted comodule; when `q` is the
quotient by a Hopf ideal `I` it is `TauCeti.HopfIdeal.weightSpace I H χ`. No surjectivity of `q` is
assumed. Weights add under multiplication of functions
(`GroupLike.mul_mem_rightWeightSubcomodule`), so a product of `n` functions of weight `χ` has
weight `χ ^ n`, and a homogeneous polynomial of degree `d` in functions of weight `χ` has weight
`χ ^ d` (`GroupLike.aeval_mem_rightWeightSubcomodule`). A character `g` of `G` is itself a function
of weight its restriction `q g` to `B`, so multiplying by `g` shifts weights by `q g`
(`GroupLike.mul_val_mem_rightWeightSubcomodule_iff`). Weight functions pull back along a morphism
of pairs of groups: for a morphism `φ : G' → G` carrying a closed subgroup `B'` into `B`, the
function `f ∘ φ` has weight `χ ∘ φ` (`BialgHom.map_mem_rightWeightSubcomodule_mapGroupLike`, stated
for a commuting square of morphisms of Hopf algebras).

On points with values in a commutative `R`-algebra `A`, a function `f` of right weight `χ`
satisfies `f(g b) = f(g) χ(b)` for every `g : H →ₐ[R] A` and `b : K →ₐ[R] A`, the product being
the convolution of `g` with `b ∘ q`
(`GroupLike.ofConv_mul_comp_apply_of_mem_rightWeightSubcomodule`).

The matrix coefficients `g ↦ φ(g m)` of a vector `m` of a comodule of `H` on which `K` coacts
through `χ` are functions of right weight `χ`. So when no nonzero function has right weight `χ`, a
flat comodule has no nonzero such vector (`GroupLike.eq_zero_of_rightWeightSubcomodule_eq_bot`).

For `q` the identity the induced comodule is the line spanned by `χ⁻¹`, on which `H` coacts
through `χ` (`GroupLike.mem_rightWeightSubcomodule_id_iff`,
`GroupLike.rightWeightSubcomodule_id_le_weightSubcomodule`). For the multiplicative group and the
character `t ↦ t³` this is the function `t ↦ t⁻³`, of weight `3` and not `-3`.

## Main declarations

* `GroupLike.rightWeightSubcomodule`: the functions with `f(g b) = χ(b) f(g)`, as a subcomodule of
  the left regular comodule.
* `GroupLike.mul_mem_rightWeightSubcomodule` and `GroupLike.pow_mem_rightWeightSubcomodule`:
  weights add under multiplication of functions.
* `GroupLike.mul_val_mem_rightWeightSubcomodule_iff`: multiplying by a character `g` of `H`
  shifts the right weight by its restriction `q g`.
* `BialgHom.map_mem_rightWeightSubcomodule_mapGroupLike`: a morphism of pairs carries functions
  of right weight `χ` to functions of right weight the image of `χ`.
* `GroupLike.aeval_mem_rightWeightSubcomodule`: a homogeneous polynomial of degree `d` in
  functions of right weight `χ` has right weight `χ ^ d`.
* `GroupLike.ofConv_mul_comp_apply_of_mem_rightWeightSubcomodule`: the equation
  `f(g b) = f(g) χ(b)` on points.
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
* `TauCeti.Comodule.induced_groupLike_eq_bot_iff`: the comodule induced from `χ` is zero exactly
  when no nonzero function has right weight `χ⁻¹`.
* `TauCeti.Comodule.counit_inducedGroupLikeLeftRegularHom`: evaluation at the identity is the
  counit.
* `GroupLike.eq_zero_of_rightWeightSubcomodule_eq_bot`: if no nonzero function has right weight
  `χ`, then a flat comodule of `H` has no nonzero vector on which `K` coacts through `χ`.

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

/-- The antipode on the functions of left weight `χ`, as a comodule morphism to the left regular
comodule: the inclusion into the regular comodule followed by `Hom.antipodeToLeftRegular`. -/
private noncomputable def leftWeightAntipode (χ : GroupLike R K) (q : H →ₐc[R] K) :
    letI := leftRegular R H
    Hom R H (χ.leftWeightSubcomodule q.toCoalgHom) H :=
  (Subcomodule.subtype (χ.leftWeightSubcomodule q.toCoalgHom)).antipodeToLeftRegular

private theorem leftWeightAntipode_apply (χ : GroupLike R K) (q : H →ₐc[R] K)
    (c : χ.leftWeightSubcomodule q.toCoalgHom) :
    leftWeightAntipode χ q c = HopfAlgebra.antipode R (c : H) := by
  rw [leftWeightAntipode, Hom.antipodeToLeftRegular_apply, Subcomodule.subtype_apply]

/-- The range of `leftWeightAntipode` is the antipode image of the functions of left weight
`χ`. -/
private theorem range_leftWeightAntipode_toLinearMap (χ : GroupLike R K) (q : H →ₐc[R] K) :
    LinearMap.range (letI := leftRegular R H; (leftWeightAntipode χ q).toLinearMap) =
      (χ.leftWeightSubcomodule q.toCoalgHom).toSubmodule.map (HopfAlgebra.antipode R) := by
  rw [leftWeightAntipode, Hom.antipodeToLeftRegular_toLinearMap, LinearMap.range_comp,
    Subcomodule.range_subtype_toLinearMap]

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
  -- The weight space is the range of a morphism to the left regular comodule, hence stable.
  rw [weightSpace_corestrict_eq_map_antipode, ← range_leftWeightAntipode_toLinearMap] at hf ⊢
  let _ := leftRegular R H
  rw [← Hom.range_toSubmodule, Subcomodule.toSubmodule_carrier] at hf ⊢
  rw [← leftRegular_coact]
  exact (Hom.range (leftWeightAntipode χ⁻¹ q)).coact_mem (Subcomodule.mem_carrier.mp hf)

/-- The weight space of `χ` for right translation through `q`, as a subcomodule of the left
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
@[simp]
theorem mem_rightWeightSubcomodule {χ : GroupLike R K} {q : H →ₐc[R] K} {f : H} :
    f ∈ χ.rightWeightSubcomodule q ↔
      (q.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul f) = f ⊗ₜ[R] (χ : K) := by
  let _ := Corestrict (M := H) q.toCoalgHom
  have h : f ∈ χ.rightWeightSubcomodule q ↔ f ∈ χ.weightSpace (M := H) := by
    let _ := leftRegular R H
    rw [← rightWeightSubcomodule_toSubmodule, Subcomodule.mem_toSubmodule]
  rw [h, GroupLike.mem_weightSpace, corestrict_coact_apply, ← LinearMap.lTensor_def,
    instSelf_coact, CoalgHom.toLinearMap_eq_ofClass]

/-- A function `f` has right weight `χ` exactly when `(id ⊗ q) (Δ f) = f ⊗ χ`, where `id ⊗ q`
is the tensor product of the algebra maps: this form is multiplicative in `f`. -/
theorem mem_rightWeightSubcomodule_iff_map_comul {χ : GroupLike R K} {q : H →ₐc[R] K} {f : H} :
    f ∈ χ.rightWeightSubcomodule q ↔
      Algebra.TensorProduct.map (AlgHom.id R H) (q : H →ₐ[R] K) (Coalgebra.comul f) =
        f ⊗ₜ[R] (χ : K) := by
  rw [mem_rightWeightSubcomodule,
    ← AlgHom.lTensor_toLinearMap_apply H (q : H →ₐ[R] K) (Coalgebra.comul f)]
  -- The coalgebra map and the algebra map of `q` have the same underlying linear map.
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
  -- `id ⊗ q` is multiplicative, and so is the comultiplication.
  rw [mem_rightWeightSubcomodule_iff_map_comul] at ha hb ⊢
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

/-- **Characters are weight functions.** A character `g` of `H`, as a function, has right weight
its restriction `q g` along `q`: it satisfies `g(x b) = g(b) g(x)`. -/
theorem val_mem_rightWeightSubcomodule_mapGroupLike (g : GroupLike R H) (q : H →ₐc[R] K) :
    (g : H) ∈ (q.mapGroupLike g).rightWeightSubcomodule q := by
  rw [mem_rightWeightSubcomodule, g.isGroupLikeElem_val.comul_eq_tmul_self,
    LinearMap.lTensor_tmul, BialgHom.val_mapGroupLike]
  rfl

/-- **Twisting by a character.** Multiplying by a character `g` of `H` shifts the right weight
by the restriction `q g` of `g` along `q`. -/
theorem mul_val_mem_rightWeightSubcomodule_iff {χ : GroupLike R K} {q : H →ₐc[R] K}
    (g : GroupLike R H) {f : H} :
    f * (g : H) ∈ (χ * q.mapGroupLike g).rightWeightSubcomodule q ↔
      f ∈ χ.rightWeightSubcomodule q := by
  refine ⟨fun h ↦ ?_, fun h ↦
    mul_mem_rightWeightSubcomodule h (val_mem_rightWeightSubcomodule_mapGroupLike g q)⟩
  -- Multiply back by the inverse character.
  have h' := mul_mem_rightWeightSubcomodule h (val_mem_rightWeightSubcomodule_mapGroupLike g⁻¹ q)
  rwa [mul_assoc f, ← val_mul, mul_inv_cancel, val_one, mul_one, map_inv,
    mul_inv_cancel_right] at h'

/-- **Weight functions along a morphism of pairs.** Let `e : H →ₐc[R] H'` and `e' : K →ₐc[R] K'`
be morphisms of Hopf algebras with `q' ∘ e = e' ∘ q`. If `f` has right weight `χ` along `q`, then
`e f` has right weight `e' χ` along `q'`.

When `K` and `K'` are commutative and `q` and `q'` are surjective, so that `B = Spec K` and
`B' = Spec K'` are closed subgroups of `G = Spec H` and `G' = Spec H'`, the square is a morphism of
affine group schemes `φ : G' → G` which carries `B'` into `B`, and the statement is that the
function `f ∘ φ` satisfies `(f ∘ φ)(g b) = χ(φ(b)) (f ∘ φ)(g)` for `b` in `B'`. -/
theorem _root_.BialgHom.map_mem_rightWeightSubcomodule_mapGroupLike {H' K' : Type*}
    [CommSemiring H'] [HopfAlgebra R H'] [Module.Flat R H'] [Semiring K'] [HopfAlgebra R K']
    {χ : GroupLike R K} (e : H →ₐc[R] H') (e' : K →ₐc[R] K') {q : H →ₐc[R] K} {q' : H' →ₐc[R] K'}
    (h : q'.comp e = e'.comp q) {f : H} (hf : f ∈ χ.rightWeightSubcomodule q) :
    e f ∈ (e'.mapGroupLike χ).rightWeightSubcomodule q' := by
  rw [mem_rightWeightSubcomodule_iff_map_comul] at hf ⊢
  have h' : (e' : K →ₐ[R] K').comp (q : H →ₐ[R] K) = (q' : H' →ₐ[R] K').comp (e : H →ₐ[R] H') :=
    congrArg (fun φ : H →ₐc[R] K' ↦ (φ : H →ₐ[R] K')) h.symm
  -- `e` commutes with the comultiplications, and `(id ⊗ q') ∘ (e ⊗ e) = (e ⊗ e') ∘ (id ⊗ q)`.
  calc Algebra.TensorProduct.map (AlgHom.id R H') (q' : H' →ₐ[R] K') (Coalgebra.comul (e f))
    _ = Algebra.TensorProduct.map (AlgHom.id R H') (q' : H' →ₐ[R] K')
          (Algebra.TensorProduct.map (e : H →ₐ[R] H') (e : H →ₐ[R] H') (Coalgebra.comul f)) :=
      congrArg _ (BialgHom.comulAlgHom_apply_map e f)
    _ = Algebra.TensorProduct.map (e : H →ₐ[R] H') (e' : K →ₐ[R] K')
          (Algebra.TensorProduct.map (AlgHom.id R H) (q : H →ₐ[R] K) (Coalgebra.comul f)) :=
      congr($(Algebra.TensorProduct.map_comp_map_of_comp_eq_right (e : H →ₐ[R] H') h')
        (Coalgebra.comul f))
    _ = e f ⊗ₜ[R] (e'.mapGroupLike χ : K') := by
      rw [hf, Algebra.TensorProduct.map_tmul, BialgHom.val_mapGroupLike, BialgHom.coe_toAlgHom,
        BialgHom.coe_toAlgHom]

/-- A product of powers `∏ i ∈ s, x i ^ m i` of functions of right weight `χ` has right weight
`χ ^ ∑ i ∈ s, m i`. -/
theorem prod_pow_mem_rightWeightSubcomodule {σ : Type*} {χ : GroupLike R K} {q : H →ₐc[R] K}
    {x : σ → H} (hx : ∀ i, x i ∈ χ.rightWeightSubcomodule q) (m : σ → ℕ) (s : Finset σ) :
    ∏ i ∈ s, x i ^ m i ∈ (χ ^ ∑ i ∈ s, m i).rightWeightSubcomodule q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact one_mem_rightWeightSubcomodule q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact mul_mem_rightWeightSubcomodule (pow_mem_rightWeightSubcomodule (hx a) _) ih

/-- **Homogeneous polynomials in weight functions.** A homogeneous polynomial of degree `d`,
evaluated at functions of right weight `χ`, has right weight `χ ^ d`. -/
theorem aeval_mem_rightWeightSubcomodule {σ : Type*} {χ : GroupLike R K} {q : H →ₐc[R] K}
    {x : σ → H} (hx : ∀ i, x i ∈ χ.rightWeightSubcomodule q) {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    MvPolynomial.aeval x p ∈ (χ ^ d).rightWeightSubcomodule q := by
  let _ := leftRegular R H
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun m hm ↦ ?_
  rw [← Algebra.smul_def, hp.degree_eq_sum_deg_support hm]
  exact SMulMemClass.smul_mem _ (prod_pow_mem_rightWeightSubcomodule hx m m.support)

/-- **Weight functions on points.** A function `f` of right weight `χ` satisfies
`f(g b) = f(g) χ(b)` for all points `g : H →ₐ[R] A` and `b : K →ₐ[R] A` with values in a
commutative `R`-algebra `A`; here `g b` is the convolution product of `g` with `b ∘ q`. -/
theorem ofConv_mul_comp_apply_of_mem_rightWeightSubcomodule {χ : GroupLike R K}
    {q : H →ₐc[R] K} {f : H} (hf : f ∈ χ.rightWeightSubcomodule q) {A : Type*} [CommSemiring A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) (b : K →ₐ[R] A) :
    (g * WithConv.toConv (b.comp (q : H →ₐ[R] K))).ofConv f = g.ofConv f * b χ := by
  -- Evaluating the pair `(g, b ∘ q)` is evaluating `(g, b)` after `id ⊗ q`.
  have hlift (t : H ⊗[R] H) :
      Algebra.TensorProduct.lift g.ofConv (b.comp (q : H →ₐ[R] K)) (fun _ _ ↦ .all _ _) t =
        Algebra.TensorProduct.lift g.ofConv b (fun _ _ ↦ .all _ _)
          ((q.toCoalgHom : H →ₗ[R] K).lTensor H t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := AlgHom.convMul_apply g (WithConv.toConv (b.comp (q : H →ₐ[R] K))) f
  rw [WithConv.ofConv_toConv, hlift, mem_rightWeightSubcomodule.mp hf,
    Algebra.TensorProduct.lift_tmul] at h
  exact h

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

/-- **The antipode exchanges left and right weight functions.** The antipode is a comodule
morphism from the functions with `F(b g) = χ(b) F(g)` under right translation to the functions
with `f(g b) = χ(b)⁻¹ f(g)` under left translation. -/
noncomputable def leftWeightAntipodeHom :
    Hom R H (χ.leftWeightSubcomodule q.toCoalgHom) (χ⁻¹.rightWeightSubcomodule q) :=
  letI := leftRegular R H
  (GroupLike.leftWeightAntipode χ q).codRestrict (χ⁻¹.rightWeightSubcomodule q) fun c ↦ by
    rw [GroupLike.leftWeightAntipode_apply, GroupLike.antipode_mem_rightWeightSubcomodule_iff,
      inv_inv]
    exact c.property

/-- The comparison `leftWeightAntipodeHom` is the antipode. -/
@[simp]
theorem coe_leftWeightAntipodeHom_apply (c : χ.leftWeightSubcomodule q.toCoalgHom) :
    (leftWeightAntipodeHom χ q c : H) = HopfAlgebra.antipode R (c : H) := by
  let _ := leftRegular R H
  rw [leftWeightAntipodeHom, Hom.codRestrict_apply, GroupLike.leftWeightAntipode_apply]

/-- The antipode on the functions of right weight `χ`, as a comodule morphism to the regular
comodule: the inclusion into the left regular comodule followed by
`Hom.antipodeOfLeftRegular`. -/
private noncomputable def rightWeightAntipode : Hom R H (χ.rightWeightSubcomodule q) H :=
  Hom.antipodeOfLeftRegular
    (letI := leftRegular R H; Subcomodule.subtype (χ.rightWeightSubcomodule q))

private theorem rightWeightAntipode_apply (f : χ.rightWeightSubcomodule q) :
    rightWeightAntipode χ q f = HopfAlgebra.antipode R (f : H) := by
  rw [rightWeightAntipode, Hom.antipodeOfLeftRegular_apply]
  let _ := leftRegular R H
  rw [Subcomodule.subtype_apply]

/-- The antipode, as a comodule morphism from the functions with `f(g b) = χ(b)⁻¹ f(g)` under
left translation to the functions with `F(b g) = χ(b) F(g)` under right translation. It is
inverse to `leftWeightAntipodeHom`. -/
noncomputable def leftWeightAntipodeInv :
    Hom R H (χ⁻¹.rightWeightSubcomodule q) (χ.leftWeightSubcomodule q.toCoalgHom) :=
  (rightWeightAntipode χ⁻¹ q).codRestrict (χ.leftWeightSubcomodule q.toCoalgHom) fun f ↦ by
    rw [rightWeightAntipode_apply, GroupLike.antipode_mem_leftWeightSubcomodule_iff]
    exact GroupLike.mem_rightWeightSubcomodule.mp f.property

/-- The comparison `leftWeightAntipodeInv` is the antipode. -/
@[simp]
theorem coe_leftWeightAntipodeInv_apply (f : χ⁻¹.rightWeightSubcomodule q) :
    (leftWeightAntipodeInv χ q f : H) = HopfAlgebra.antipode R (f : H) := by
  rw [leftWeightAntipodeInv, Hom.codRestrict_apply, rightWeightAntipode_apply]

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

/-- **Vanishing of an induced comodule.** The comodule induced from a character `χ` is zero
exactly when there is no nonzero function with `f(g b) = χ(b)⁻¹ f(g)`. -/
theorem induced_groupLike_eq_bot_iff :
    letI := groupLike (R := R) (C := K) (M := R) χ
    induced q.toCoalgHom R = ⊥ ↔ χ⁻¹.rightWeightSubcomodule q = ⊥ := by
  let _ := leftRegular R H
  let _ := groupLike (R := R) (C := K) (M := R) χ
  refine ⟨fun h ↦ eq_bot_iff.mpr fun f hf ↦ ?_, fun h ↦ eq_bot_iff.mpr fun t ht ↦ ?_⟩
  · -- The element `1 ⊗ S f` of the induced comodule vanishes, and `f` is recovered from it.
    have h0 : (inducedGroupLikeLeftRegularInv χ q ⟨f, hf⟩ : R ⊗[R] H) = 0 :=
      Subcomodule.mem_bot.mp ((SetLike.ext_iff.mp h _).mp (Subtype.property _))
    have hf' := congrArg Subtype.val
      (inducedGroupLikeLeftRegularHom_inducedGroupLikeLeftRegularInv χ q ⟨f, hf⟩)
    rw [coe_inducedGroupLikeLeftRegularHom_apply, h0, map_zero, map_zero] at hf'
    exact Subcomodule.mem_bot.mpr hf'.symm
  · -- The function attached to `t` vanishes, and `t` is recovered from it.
    have h0 : (inducedGroupLikeLeftRegularHom χ q ⟨t, ht⟩ : H) = 0 :=
      Subcomodule.mem_bot.mp ((SetLike.ext_iff.mp h _).mp (Subtype.property _))
    have ht' := congrArg Subtype.val
      (inducedGroupLikeLeftRegularInv_inducedGroupLikeLeftRegularHom χ q ⟨t, ht⟩)
    rw [coe_inducedGroupLikeLeftRegularInv_apply, h0, map_zero, TensorProduct.tmul_zero] at ht'
    exact Subcomodule.mem_bot.mpr ht'.symm

/-- The comparison from the comodule induced from `χ` to the functions with
`f(g b) = χ(b)⁻¹ f(g)` is bijective. -/
theorem inducedGroupLikeLeftRegularHom_bijective :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Function.Bijective (inducedGroupLikeLeftRegularHom χ q) :=
  Function.bijective_iff_has_inverse.mpr ⟨inducedGroupLikeLeftRegularInv χ q,
    inducedGroupLikeLeftRegularInv_inducedGroupLikeLeftRegularHom χ q,
    inducedGroupLikeLeftRegularHom_inducedGroupLikeLeftRegularInv χ q⟩

/-- The comparison from the functions with `f(g b) = χ(b)⁻¹ f(g)` to the comodule induced from
`χ` is bijective. -/
theorem inducedGroupLikeLeftRegularInv_bijective :
    letI := groupLike (R := R) (C := K) (M := R) χ
    Function.Bijective (inducedGroupLikeLeftRegularInv χ q) :=
  Function.bijective_iff_has_inverse.mpr ⟨inducedGroupLikeLeftRegularHom χ q,
    inducedGroupLikeLeftRegularHom_inducedGroupLikeLeftRegularInv χ q,
    inducedGroupLikeLeftRegularInv_inducedGroupLikeLeftRegularHom χ q⟩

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

namespace GroupLike

section Vanishing

open TauCeti TauCeti.Comodule

-- The proof subtracts linear maps into `H ⊗[R] K`, so `H` is a ring in this section.
variable {R : Type u} {H : Type v} {K : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
variable [Semiring K] [HopfAlgebra R K]
variable {M : Type*} [AddCommGroup M] [Module R M] [Comodule R H M] [Module.Flat R M]

/-- **No semi-invariant functions, no semi-invariant vectors.** If no nonzero function in `H` has
right weight `χ`, then a flat comodule `M` of `H` has no nonzero vector on which `K` coacts
through `χ`: a vector `m` whose coaction, restricted along `q`, is `m ⊗ χ`, vanishes. Indeed the
coefficients of such a vector are functions of right weight `χ`. -/
theorem eq_zero_of_rightWeightSubcomodule_eq_bot {χ : GroupLike R K} {q : H →ₐc[R] K}
    (h : χ.rightWeightSubcomodule q = ⊥) {m : M}
    (hm : (q.toCoalgHom : H →ₗ[R] K).lTensor M (coact m) = m ⊗ₜ[R] (χ : K)) :
    m = 0 := by
  -- The defect `f ↦ ∑ f₁ ⊗ q f₂ - f ⊗ χ` of the weight equation is injective by hypothesis.
  let D : H →ₗ[R] H ⊗[R] K :=
    (q.toCoalgHom : H →ₗ[R] K).lTensor H ∘ₗ Coalgebra.comul - (TensorProduct.mk R H K).flip χ
  have hD : Function.Injective D := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun f hf ↦ ?_)
    have hf' : f ∈ χ.rightWeightSubcomodule q := mem_rightWeightSubcomodule.mpr (sub_eq_zero.mp hf)
    let _ := leftRegular R H
    rw [h] at hf'
    exact Subcomodule.mem_bot.mp hf'
  -- By flatness it stays injective on `M ⊗ H`, where it kills the coaction of `m`.
  have key (s : M ⊗[R] H) : ((TensorProduct.mk R H K).flip χ).lTensor M s =
      TensorProduct.assoc R M H K (s ⊗ₜ[R] (χ : K)) := by
    induction s using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  refine coact_eq_zero.mp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := M) D hD ?_)
  have hc := lTensor_map_comp_comul_rTensor_coact (R := R) (C := H)
    (LinearMap.id : M →ₗ[R] M) (LinearMap.id : H →ₗ[R] H) (q.toCoalgHom : H →ₗ[R] K) m
  simp only [LinearMap.rTensor_id, LinearMap.id_apply, TensorProduct.map_id, LinearMap.id_comp]
    at hc
  rw [hm, LinearMap.rTensor_tmul, ← LinearMap.lTensor_def] at hc
  rw [map_zero, LinearMap.lTensor_sub, LinearMap.sub_apply, hc, key, sub_self]

end Vanishing

end GroupLike
