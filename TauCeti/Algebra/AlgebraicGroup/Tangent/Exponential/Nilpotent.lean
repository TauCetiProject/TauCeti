/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Exponentials of tangent vectors with values in a nilpotent ideal

Let `H` be a commutative bialgebra over `k`, the coordinate ring of an affine monoid `G`, and let
`B` be a commutative `k`-algebra which is a `ℚ`-algebra. A tangent vector `d` at the identity with
values in `B` is a linear map `δ : H → B` satisfying the Leibniz rule at the counit, and a point
`g ∈ G(B)` is an algebra map `H → B`. Both live in the convolution algebra of linear maps
`H → B`, in which the Leibniz rule reads `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` and multiplicativity reads
`g ∘ mul = g ⊠ g` (`WithConv.mulTensor`).

If `δ` is nilpotent for convolution, its exponential `exp δ = ∑ δⁿ / n!` is again multiplicative
and unital, so it is a point; if `g - 1` is nilpotent, the logarithm `log g` satisfies the Leibniz
rule, so it is a tangent vector (`TauCeti.Bialgebra.toConv_exp_comp_mul'`,
`TauCeti.Bialgebra.toConv_log_comp_mul'`). Precomposition
with the multiplication of `H` is a ring homomorphism of convolution algebras, and it takes `δ` to
the sum of the two commuting elements `1 ⊠ δ` and `δ ⊠ 1`; the exponential turns this sum into the
product `exp δ ⊠ exp δ`, and the logarithm turns `g ⊠ g = (g ⊠ 1) (1 ⊠ g)` into a sum.

For an ideal `I` of `B`, the **congruence tangent vectors** of level `I` are those with values in
`I` (`TauCeti.Bialgebra.congruenceTangent`), the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. When `I` is
nilpotent and `H` is a Hopf algebra, exponential and logarithm are mutually inverse bijections
between them and the congruence subgroup `G(B)_I` of points congruent to `1` modulo `I`
(`TauCeti.HopfAlgebra.congruenceExpEquiv`). This is not a group isomorphism: the group law of
`G(B)_I` corresponds to the Baker–Campbell–Hausdorff law on tangent vectors. For
`B = R[t] ⧸ (t ^ M)` and `I = (t ^ N)` with `0 < N`, it is the exponential of the congruence
subgroup `K_N ⊆ G(R[t] ⧸ (t ^ M))` of the jet group, and the formal loop group version is
obtained by gluing these levels.

## Main definitions

* `TauCeti.Bialgebra.congruenceTangent k H I`: the tangent vectors with values in the ideal `I`.
* `TauCeti.HopfAlgebra.congruenceExpEquiv`: for a nilpotent ideal `I`, the exponential bijection
  from the congruence tangent vectors of level `I` onto the congruence subgroup of level `I`.

## Main results

* `Derivation.toConv_algEquivSelf_comp_comp_mul'`: the Leibniz rule of a tangent vector, read in
  the convolution algebra of linear maps `H → B`.
* `TauCeti.Bialgebra.toConv_exp_comp_mul'`: the exponential of a nilpotent convolution element
  satisfying the Leibniz rule is multiplicative.
* `TauCeti.Bialgebra.toConv_log_comp_mul'`: the logarithm of a multiplicative convolution element
  `g` with `g - 1` nilpotent satisfies the Leibniz rule.
* `TauCeti.HopfAlgebra.toConv_congruenceExpEquiv_apply` and
  `TauCeti.HopfAlgebra.toConv_algEquivSelf_comp_congruenceExpEquiv_symm_apply`: the bijection is
  the exponential series, and its inverse is the logarithm series, in the convolution algebra.
* `TauCeti.HopfAlgebra.congruenceExpEquiv_add`: on commuting tangent vectors, the exponential takes
  sums to products.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, North-Holland (1970), Chapitre II,
  §6, no. 3 (exponentials of nilpotent elements of Lie algebras of affine groups).
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
-/

public section

open WithConv TensorProduct

namespace Derivation

open TauCeti.Bialgebra

section Leibniz

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

/-- **The Leibniz rule in plain coefficients.** A tangent vector `d` with values in `B`, read in
`B` as the linear map `δ = algEquivSelf ∘ d`, satisfies `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1` in the
convolution algebra. -/
theorem toConv_algEquivSelf_comp_comp_mul' (d : Derivation k H (CounitAlgebra k H B)) :
    toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B) ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H B))) +
        mulTensor (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H B))) 1 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add, LinearMap.add_apply,
    mulTensor_apply_tmul, LinearMap.convOne_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe, CounitAlgebra.algEquivSelf_apply_mul]
  ring

end Leibniz

end Derivation

namespace TauCeti

namespace Bialgebra

section ConvolutionHoms

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

/-- Precomposition with the multiplication of `H`, a homomorphism of convolution algebras because
the multiplication is a coalgebra map. -/
private theorem toConv_comp_mul'_eq_convPrecomp (f : WithConv (H →ₗ[k] B)) :
    toConv (f.ofConv ∘ₗ LinearMap.mul' k H) =
      (_root_.Bialgebra.mulCoalgHom k H).convPrecomp f :=
  (rfl)

/-- The exterior product `f ↦ 1 ⊠ f` against the convolution unit, as a ring homomorphism. -/
private noncomputable def mulTensorOneLeft :
    WithConv (H →ₗ[k] B) →+* WithConv (H ⊗[k] H →ₗ[k] B) where
  toFun f := mulTensor 1 f
  map_one' := mulTensor_one_one
  map_mul' f g := by rw [mulTensor_convMul, one_mul]
  map_zero' := mulTensor_zero_right _
  map_add' f g := mulTensor_add_right _ _ _

/-- The exterior product `f ↦ f ⊠ 1` against the convolution unit, as a ring homomorphism. -/
private noncomputable def mulTensorOneRight :
    WithConv (H →ₗ[k] B) →+* WithConv (H ⊗[k] H →ₗ[k] B) where
  toFun f := mulTensor f 1
  map_one' := mulTensor_one_one
  map_mul' f g := by rw [mulTensor_convMul, one_mul]
  map_zero' := mulTensor_zero_left _
  map_add' f g := mulTensor_add_left _ _ _

/-- Evaluation at the group-like element `1`, a ring homomorphism out of the convolution
algebra. -/
private noncomputable def evalOne : WithConv (H →ₗ[k] B) →+* B where
  toFun f := f.ofConv 1
  map_one' := by simp
  map_mul' f g := IsGroupLikeElem.ofConv_convMul_apply IsGroupLikeElem.one f g
  map_zero' := rfl
  map_add' f g := rfl

/-- The two exterior products against the convolution unit commute. -/
private theorem commute_mulTensor_one (f g : WithConv (H →ₗ[k] B)) :
    Commute (mulTensor 1 f) (mulTensor g 1) := by
  rw [Commute, SemiconjBy, mulTensor_convMul, mulTensor_convMul, one_mul, mul_one, one_mul,
    mul_one]

variable [Algebra ℚ B]

/-- **The exponential of a nilpotent tangent vector is multiplicative.** If a nilpotent element
`δ` of the convolution algebra satisfies the Leibniz rule `δ ∘ mul = 1 ⊠ δ + δ ⊠ 1`, then its
exponential satisfies `exp δ ∘ mul = exp δ ⊠ exp δ`. -/
theorem toConv_exp_comp_mul' {δ : WithConv (H →ₗ[k] B)} (hδ : IsNilpotent δ)
    (hmul : toConv (δ.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor 1 δ + mulTensor δ 1) :
    toConv ((IsNilpotent.exp δ).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor (IsNilpotent.exp δ) (IsNilpotent.exp δ) := by
  rw [toConv_comp_mul'_eq_convPrecomp, IsNilpotent.map_exp hδ,
    ← toConv_comp_mul'_eq_convPrecomp, hmul,
    IsNilpotent.exp_add_of_commute (commute_mulTensor_one δ δ) (hδ.map mulTensorOneLeft)
      (hδ.map mulTensorOneRight)]
  -- The two factors are the images of `exp δ` under the ring homomorphisms `1 ⊠ -` and `- ⊠ 1`.
  have hL : IsNilpotent.exp (mulTensor 1 δ) = mulTensor 1 (IsNilpotent.exp δ) :=
    (IsNilpotent.map_exp hδ mulTensorOneLeft).symm
  have hR : IsNilpotent.exp (mulTensor δ 1) = mulTensor (IsNilpotent.exp δ) 1 :=
    (IsNilpotent.map_exp hδ mulTensorOneRight).symm
  rw [hL, hR, mulTensor_convMul, one_mul, mul_one]

/-- The exponential of a nilpotent tangent vector is unital. -/
theorem ofConv_exp_apply_one {δ : WithConv (H →ₗ[k] B)} (hδ : IsNilpotent δ)
    (hmul : toConv (δ.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor 1 δ + mulTensor δ 1) :
    (IsNilpotent.exp δ).ofConv 1 = 1 := by
  -- The Leibniz rule at `1 ⊗ 1` gives `δ 1 = 2 δ 1`, so `δ 1 = 0`.
  have h1 : δ.ofConv 1 = 0 := by
    have h := congrArg (fun F => F.ofConv ((1 : H) ⊗ₜ[k] (1 : H))) hmul
    simp only [LinearMap.comp_apply, LinearMap.mul'_apply, mul_one, ofConv_add,
      LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply, Bialgebra.counit_one,
      map_one, one_mul] at h
    linear_combination -h
  change evalOne (IsNilpotent.exp δ) = 1
  rw [IsNilpotent.map_exp hδ evalOne]
  change IsNilpotent.exp (δ.ofConv 1) = 1
  rw [h1, IsNilpotent.exp_zero]

/-- **The logarithm of a unipotent point satisfies the Leibniz rule.** If an element `g` of the
convolution algebra is multiplicative, `g ∘ mul = g ⊠ g`, and `g - 1` is nilpotent, then
`log g ∘ mul = 1 ⊠ log g + log g ⊠ 1`. -/
theorem toConv_log_comp_mul' {g : WithConv (H →ₗ[k] B)} (hg : IsNilpotent (g - 1))
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' k H) = mulTensor g g) :
    toConv ((IsNilpotent.log g).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 (IsNilpotent.log g) + mulTensor (IsNilpotent.log g) 1 := by
  have hL : IsNilpotent (mulTensor (1 : WithConv (H →ₗ[k] B)) g - 1) := by
    have h := hg.map mulTensorOneLeft
    rw [map_sub, map_one] at h
    exact h
  have hR : IsNilpotent (mulTensor g (1 : WithConv (H →ₗ[k] B)) - 1) := by
    have h := hg.map mulTensorOneRight
    rw [map_sub, map_one] at h
    exact h
  have hgg : mulTensor g g = mulTensor 1 g * mulTensor g 1 := by
    rw [mulTensor_convMul, one_mul, mul_one]
  rw [toConv_comp_mul'_eq_convPrecomp, IsNilpotent.map_log hg,
    ← toConv_comp_mul'_eq_convPrecomp, hmul, hgg,
    IsNilpotent.log_mul_of_commute (commute_mulTensor_one g g) hL hR]
  -- The two summands are the images of `log g` under the ring homomorphisms `1 ⊠ -` and `- ⊠ 1`.
  exact congrArg₂ (· + ·) (IsNilpotent.map_log hg mulTensorOneLeft).symm
    (IsNilpotent.map_log hg mulTensorOneRight).symm

end ConvolutionHoms

section CongruenceTangent

variable (k H : Type*) {B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

/-- **The congruence tangent vectors of level `I`**: the tangent vectors at the identity with values
in the ideal `I` of `B`, the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. -/
def congruenceTangent (I : Ideal B) : Submodule B (Derivation k H (CounitAlgebra k H B)) where
  carrier := {d | ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I}
  add_mem' {d d'} hd hd' h := by
    rw [add_apply, map_add]
    exact I.add_mem (hd h) (hd' h)
  zero_mem' h := by rw [zero_apply, map_zero]; exact I.zero_mem
  smul_mem' b d hd h := by
    rw [algEquivSelf_derivation_smul_apply]
    exact I.mul_mem_left b (hd h)

variable {k H}

@[simp]
theorem mem_congruenceTangent_iff {I : Ideal B} {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔ ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I :=
  Iff.rfl

/-- The congruence tangent vectors increase with the level. -/
theorem congruenceTangent_mono {I J : Ideal B} (hIJ : I ≤ J) :
    congruenceTangent k H I ≤ congruenceTangent k H J :=
  fun _ hd h => hIJ (hd h)

/-- A change of coefficients `φ : B → C` carrying `I` into `J` carries the congruence tangent
vectors of level `I` to those of level `J`. -/
theorem mapValue_mem_congruenceTangent {C : Type*} [CommRing C] [Algebra k C] {I : Ideal B}
    {J : Ideal C} (φ : B →ₐ[k] C) (hIJ : I ≤ J.comap φ) {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ congruenceTangent k H I) :
    Derivation.mapValue φ d ∈ congruenceTangent k H J := fun h => by
  rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map]
  exact hIJ (hd h)

end CongruenceTangent

end Bialgebra

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra

section Exp

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing B]
  [Algebra k B]

/-- A linear map with values in an ideal `I` is killed by reduction modulo `I`. -/
private theorem convPostcomp_mkₐ_eq_zero {I : Ideal B} {f : WithConv (H →ₗ[k] B)}
    (hf : ∀ h, f.ofConv h ∈ I) : (Ideal.Quotient.mkₐ k I).convPostcomp f = 0 := by
  ext h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using hf h

/-- A linear map is killed by reduction modulo `I` exactly when it has values in `I`. -/
private theorem forall_mem_of_convPostcomp_mkₐ_eq_zero {I : Ideal B} {f : WithConv (H →ₗ[k] B)}
    (hf : (Ideal.Quotient.mkₐ k I).convPostcomp f = 0) (h : H) : f.ofConv h ∈ I := by
  have := congrArg (fun F => F.ofConv h) hf
  simpa [Ideal.Quotient.eq_zero_iff_mem] using this

/-- A linear map with values in a nilpotent ideal is nilpotent for convolution. -/
private theorem isNilpotent_of_forall_mem {I : Ideal B} (hI : IsNilpotent I)
    {f : WithConv (H →ₗ[k] B)} (hf : ∀ h, f.ofConv h ∈ I) : IsNilpotent f := by
  obtain ⟨n, hn⟩ := hI
  -- Use the exponent `n + 1`, which is nonzero, so that powers commute with restriction of scalars.
  have hn' : I ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  refine ⟨n + 1, ofConv_injective (LinearMap.ext fun h => ?_)⟩
  have hmem := LinearMap.convPow_apply_mem_pow (M := I.restrictScalars k) hf (n + 1) h
  rw [← Submodule.restrictScalars_pow n.succ_ne_zero, hn'] at hmem
  simpa using hmem

variable [Algebra ℚ B]

/-- The point `exp δ` of a tangent vector `d` whose convolution element `δ` is nilpotent. -/
private noncomputable def expPointOfNilpotent (d : Derivation k H (CounitAlgebra k H B))
    (hd : IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B)))) :
    WithConv (H →ₐ[k] B) :=
  toConv (AlgHom.ofLinearMap (IsNilpotent.exp (toConv
      ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ (d : H →ₗ[k] CounitAlgebra k H B)))).ofConv
    (ofConv_exp_apply_one hd (by
      rw [← d.toConv_algEquivSelf_comp_comp_mul', ofConv_toConv, LinearMap.comp_assoc]))
    fun a b => by
      have h := congrArg (fun F => F.ofConv (a ⊗ₜ[k] b)) (toConv_exp_comp_mul' hd (by
        rw [← d.toConv_algEquivSelf_comp_comp_mul', ofConv_toConv, LinearMap.comp_assoc]))
      simpa only [ofConv_toConv, LinearMap.comp_apply, LinearMap.mul'_apply,
        mulTensor_apply_tmul] using h)

private theorem toConv_expPointOfNilpotent (d : Derivation k H (CounitAlgebra k H B))
    (hd : IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B)))) :
    toConv (expPointOfNilpotent d hd).ofConv.toLinearMap =
      IsNilpotent.exp (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B))) :=
  rfl

/-- The tangent vector `log g` of a point `g` with `g - 1` nilpotent. -/
private noncomputable def logDerivationOfNilpotent (g : WithConv (H →ₐ[k] B))
    (hg : IsNilpotent (toConv g.ofConv.toLinearMap - 1)) :
    Derivation k H (CounitAlgebra k H B) :=
  have hmul := toConv_log_comp_mul' hg (AlgHom.toConv_toLinearMap_comp_mul' g.ofConv)
  { toLinearMap := (CounitAlgebra.algEquivSelf k H B).symm.toLinearMap ∘ₗ
      (IsNilpotent.log (toConv g.ofConv.toLinearMap)).ofConv
    map_one_eq_zero' := by
      -- The Leibniz rule at `1 ⊗ 1` gives `log g 1 = 2 log g 1`.
      have h := congrArg (fun F => F.ofConv ((1 : H) ⊗ₜ[k] (1 : H))) hmul
      simp only [LinearMap.comp_apply, LinearMap.mul'_apply, mul_one, ofConv_add,
        LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply, Bialgebra.counit_one,
        map_one, one_mul] at h
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, EmbeddingLike.map_eq_zero_iff]
      linear_combination -h
    leibniz' a b := by
      have h := congrArg (fun F => F.ofConv (a ⊗ₜ[k] b)) hmul
      simp only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add,
        LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply] at h
      apply (CounitAlgebra.algEquivSelf k H B).injective
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_add,
        CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply, h]
      ring }

private theorem toConv_logDerivationOfNilpotent (g : WithConv (H →ₐ[k] B))
    (hg : IsNilpotent (toConv g.ofConv.toLinearMap - 1)) :
    toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (logDerivationOfNilpotent g hg : H →ₗ[k] CounitAlgebra k H B)) =
      IsNilpotent.log (toConv g.ofConv.toLinearMap) := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  simp only [logDerivationOfNilpotent, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply]

variable {I : Ideal B}

omit [Algebra ℚ B] in
/-- The convolution element of a congruence tangent vector of level `I` has values in `I`. -/
private theorem forall_mem_of_mem_congruenceTangent {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ congruenceTangent k H I) (h : H) :
    (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B))).ofConv h ∈ I :=
  hd h

omit [Algebra ℚ B] in
/-- The convolution element of a congruence tangent vector of nilpotent level is nilpotent. -/
private theorem isNilpotent_of_mem_congruenceTangent (hI : IsNilpotent I)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    IsNilpotent (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H B))) :=
  isNilpotent_of_forall_mem hI (forall_mem_of_mem_congruenceTangent hd)

omit [Algebra ℚ B] in
/-- For a point `g` congruent to `1` modulo `I`, the linear map `g - 1` has values in `I`. -/
private theorem forall_mem_of_mem_congruenceSubgroup {g : WithConv (H →ₐ[k] B)}
    (hg : g ∈ congruenceSubgroup k H I) (h : H) :
    (toConv g.ofConv.toLinearMap - 1).ofConv h ∈ I := by
  simpa using mem_congruenceSubgroup_iff.1 hg h

omit [Algebra ℚ B] in
/-- A tangent vector is determined by its convolution element. -/
private theorem derivation_ext_of_toConv {d d' : Derivation k H (CounitAlgebra k H B)}
    (h : toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B)) =
      toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d' : H →ₗ[k] CounitAlgebra k H B))) : d = d' :=
  Derivation.ext fun a => (CounitAlgebra.algEquivSelf k H B).injective
    (LinearMap.congr_fun (congrArg ofConv h) a)

omit [Algebra ℚ B] in
/-- A point is determined by its convolution element. -/
private theorem point_ext_of_toConv {g g' : WithConv (H →ₐ[k] B)}
    (h : toConv g.ofConv.toLinearMap = toConv g'.ofConv.toLinearMap) : g = g' :=
  ofConv_injective (AlgHom.toLinearMap_injective (congrArg ofConv h))

/-- The exponential of a congruence tangent vector of nilpotent level `I` is congruent to `1`
modulo `I`: modulo `I` the tangent vector vanishes, so its exponential is `1`. -/
private theorem expPointOfNilpotent_mem (hI : IsNilpotent I)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    expPointOfNilpotent d (isNilpotent_of_mem_congruenceTangent hI hd) ∈
      congruenceSubgroup k H I := by
  have h0 := convPostcomp_mkₐ_eq_zero (forall_mem_of_mem_congruenceTangent hd)
  refine mem_congruenceSubgroup_iff.2 fun h => ?_
  have hmem := forall_mem_of_convPostcomp_mkₐ_eq_zero (I := I)
    (f := toConv (expPointOfNilpotent d
      (isNilpotent_of_mem_congruenceTangent hI hd)).ofConv.toLinearMap - 1) (by
    rw [map_sub, map_one, toConv_expPointOfNilpotent,
      IsNilpotent.map_exp (isNilpotent_of_mem_congruenceTangent hI hd), h0,
      IsNilpotent.exp_zero, sub_self]) h
  simpa using hmem

/-- The logarithm of a point congruent to `1` modulo a nilpotent ideal `I` has values in `I`:
modulo `I` the point is `1`, so its logarithm vanishes. -/
private theorem logDerivationOfNilpotent_mem (hI : IsNilpotent I) {g : WithConv (H →ₐ[k] B)}
    (hg : g ∈ congruenceSubgroup k H I) :
    logDerivationOfNilpotent g (isNilpotent_of_forall_mem hI
      (forall_mem_of_mem_congruenceSubgroup hg)) ∈ congruenceTangent k H I := by
  have h1 := convPostcomp_mkₐ_eq_zero (forall_mem_of_mem_congruenceSubgroup hg)
  rw [map_sub, map_one, sub_eq_zero] at h1
  have hlog := forall_mem_of_convPostcomp_mkₐ_eq_zero (I := I)
    (f := toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
      (logDerivationOfNilpotent g (isNilpotent_of_forall_mem hI
        (forall_mem_of_mem_congruenceSubgroup hg)) : H →ₗ[k] CounitAlgebra k H B))) (by
    rw [toConv_logDerivationOfNilpotent, IsNilpotent.map_log
      (isNilpotent_of_forall_mem hI (forall_mem_of_mem_congruenceSubgroup hg)), h1,
      IsNilpotent.log_one])
  exact hlog

variable (k H) in
/-- **The exponential of congruence tangent vectors** of nilpotent level. For a nilpotent ideal
`I` of a commutative `ℚ`-algebra `B`, the exponential `d ↦ exp δ = ∑ δⁿ / n!`, computed in the
convolution algebra of linear maps `H → B`, is a bijection from the tangent vectors with values
in `I` onto the points of `G(B)` congruent to `1` modulo `I`; its inverse is the logarithm
`g ↦ log g = ∑ (-1)ⁿ⁺¹ (g - 1)ⁿ / n`. -/
noncomputable def congruenceExpEquiv (hI : IsNilpotent I) :
    congruenceTangent k H I ≃ congruenceSubgroup k H I where
  toFun d := ⟨_, expPointOfNilpotent_mem hI d.property⟩
  invFun g := ⟨_, logDerivationOfNilpotent_mem hI g.property⟩
  left_inv d := Subtype.ext <| derivation_ext_of_toConv <| by
    rw [toConv_logDerivationOfNilpotent, toConv_expPointOfNilpotent,
      IsNilpotent.log_exp (isNilpotent_of_mem_congruenceTangent hI d.property)]
  right_inv g := Subtype.ext <| point_ext_of_toConv <| by
    rw [toConv_expPointOfNilpotent, toConv_logDerivationOfNilpotent,
      IsNilpotent.exp_log
        (isNilpotent_of_forall_mem hI (forall_mem_of_mem_congruenceSubgroup g.property))]

/-- **The exponential series.** In the convolution algebra, the exponential of a congruence
tangent vector `d` of nilpotent level is `exp δ`, for `δ` the convolution element of `d`. -/
theorem toConv_congruenceExpEquiv_apply (hI : IsNilpotent I) (d : congruenceTangent k H I) :
    toConv (congruenceExpEquiv k H hI d : WithConv (H →ₐ[k] B)).ofConv.toLinearMap =
      IsNilpotent.exp (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B))) :=
  (rfl)

/-- **The logarithm series.** In the convolution algebra, the inverse of the exponential takes a
point `g` congruent to `1` modulo a nilpotent ideal to `log g`. -/
theorem toConv_algEquivSelf_comp_congruenceExpEquiv_symm_apply (hI : IsNilpotent I)
    (g : congruenceSubgroup k H I) :
    toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (((congruenceExpEquiv k H hI).symm g : Derivation k H (CounitAlgebra k H B)) :
          H →ₗ[k] CounitAlgebra k H B)) =
      IsNilpotent.log (toConv (g : WithConv (H →ₐ[k] B)).ofConv.toLinearMap) :=
  toConv_logDerivationOfNilpotent _
    (isNilpotent_of_forall_mem hI (forall_mem_of_mem_congruenceSubgroup g.property))

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem congruenceExpEquiv_zero (hI : IsNilpotent I) :
    (congruenceExpEquiv k H hI 0 : WithConv (H →ₐ[k] B)) = 1 := by
  refine point_ext_of_toConv ?_
  rw [toConv_congruenceExpEquiv_apply, AlgHom.toLinearMap_convOne, ZeroMemClass.coe_zero,
    Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero, IsNilpotent.exp_zero]

/-- **The exponential takes commuting sums to products.** If the convolution elements of two
congruence tangent vectors of nilpotent level commute, the exponential of their sum is the
product of their exponentials. This holds in particular for a commutative group, and for two
multiples of one tangent vector. -/
theorem congruenceExpEquiv_add (hI : IsNilpotent I) {d d' : congruenceTangent k H I}
    (hdd' : Commute (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B)))
      (toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        ((d' : Derivation k H (CounitAlgebra k H B)) : H →ₗ[k] CounitAlgebra k H B)))) :
    (congruenceExpEquiv k H hI (d + d') : WithConv (H →ₐ[k] B)) =
      congruenceExpEquiv k H hI d * congruenceExpEquiv k H hI d' := by
  refine point_ext_of_toConv ?_
  rw [AlgHom.toLinearMap_convMul, toConv_congruenceExpEquiv_apply,
    toConv_congruenceExpEquiv_apply, toConv_congruenceExpEquiv_apply, Submodule.coe_add,
    Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    IsNilpotent.exp_add_of_commute hdd' (isNilpotent_of_mem_congruenceTangent hI d.property)
      (isNilpotent_of_mem_congruenceTangent hI d'.property)]

end Exp

end HopfAlgebra

end TauCeti
