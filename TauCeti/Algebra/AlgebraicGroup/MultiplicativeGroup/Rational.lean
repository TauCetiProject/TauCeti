/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.HopfAlgebra.Form.Counit
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The rational multiplicative group

Let `R` be a domain with fraction field `K`. The **rational multiplicative group** over `R` is the
affine group with coordinate ring `K[t, t⁻¹] ×_K R`, the ring of the Laurent polynomials `f` over
`K` with `f(1) ∈ R`. For `R = ℤ[1/p]` and `K = ℚ` it is the group `𝔾ₘ^rat` whose classifying stack
is the motivic Galois stack of an algebraic closure of `𝔽_p`, in the work of Scholze.

Its generic fibre is the multiplicative group over `K`, and its characters are the powers of `t`.
If `K` has characteristic zero, its fibre over a ring of characteristic `ℓ > 0` is trivial. So a
representation is a rational grading, without a grading modulo `ℓ`.

## Main declarations

* `TauCeti.RationalLaurent R K`: the coordinate ring `K[t, t⁻¹] ×_K R`, a flat Hopf algebra over
  `R`, with `TauCeti.RationalLaurent.mem_iff`: the condition `f(1) ∈ R`.
* `TauCeti.RationalLaurent.baseChangeBialgEquiv`: the generic fibre is the multiplicative group.
* `TauCeti.RationalLaurent.isGroupLikeElem_iff`: the characters are the powers of `t`.
* `TauCeti.RationalLaurent.algebraMap_tensor_bijective`: the fibre in positive characteristic is
  trivial.

## References

* P. Scholze, *Berkovich motives*, the construction before Proposition 11.6.
-/

public section

open scoped TensorProduct LaurentPolynomial nonZeroDivisors
open LaurentPolynomial

namespace TauCeti

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The coordinate ring `K[t, t⁻¹] ×_K R` of the rational multiplicative group over `R`: the Laurent
polynomials over the fraction field `K` whose value at `1` lies in `R`. -/
noncomputable abbrev RationalLaurent : Subalgebra R K[T;T⁻¹] :=
  Subalgebra.counitPreimage R K K[T;T⁻¹]

namespace RationalLaurent

variable {R K} in
omit [IsFractionRing R K] in
/-- A Laurent polynomial over `K` lies in the coordinate ring of the rational multiplicative group
exactly when its value at `1` lies in the image of `R`. -/
theorem mem_iff {f : K[T;T⁻¹]} :
    f ∈ RationalLaurent R K ↔ ∃ r : R, algebraMap R K r = laurentEval (1 : Kˣ) f := by
  rw [Subalgebra.mem_counitPreimage, Algebra.mem_bot, Set.mem_range,
    ← MultiplicativeGroup.counitAlgHom_eq_laurentEval_one, Bialgebra.counitAlgHom_apply]

/-- The coordinate ring of the rational multiplicative group is flat over `R`. -/
instance flat : Module.Flat R (RationalLaurent R K) :=
  have : Module.Flat R K := IsLocalization.flat K R⁰
  Subalgebra.flat_counitPreimage R K K[T;T⁻¹]

include K in
private theorem isDomain : IsDomain R :=
  (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)

private theorem compatibleSMul :
    TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] :=
  IsLocalization.tensorProduct_compatibleSMul R⁰ K _ _

/-- The Hopf algebra structure on the coordinate ring of the rational multiplicative group,
restricted from `K[t, t⁻¹]`. -/
noncomputable instance hopfAlgebra : HopfAlgebra R (RationalLaurent R K) :=
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] :=
    IsLocalization.tensorProduct_compatibleSMul R⁰ K _ _
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).hopfAlgebra

/-- **The generic fibre of the rational multiplicative group is the multiplicative group.** -/
noncomputable def baseChangeBialgEquiv : K ⊗[R] RationalLaurent R K ≃ₐc[K] K[T;T⁻¹] :=
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] :=
    IsLocalization.tensorProduct_compatibleSMul R⁰ K _ _
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).baseChangeBialgEquiv R⁰
    (Subalgebra.span_counitPreimage R K K[T;T⁻¹])

variable {R K}

/-- The isomorphism of the generic fibre with the multiplicative group sends `c ⊗ f` to `c • f`. -/
@[simp]
theorem baseChangeBialgEquiv_tmul (c : K) (f : RationalLaurent R K) :
    baseChangeBialgEquiv R K (c ⊗ₜ f) = c • (f : K[T;T⁻¹]) :=
  have : IsDomain R := isDomain R K
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] := compatibleSMul R K
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).baseChangeBialgEquiv_tmul R⁰
    (Subalgebra.span_counitPreimage R K K[T;T⁻¹]) c f

/-- The counit of the rational multiplicative group is the restriction of the counit of the
multiplicative group over `K`. -/
theorem algebraMap_counit (f : RationalLaurent R K) :
    algebraMap R K (Coalgebra.counit (R := R) f) = Coalgebra.counit (R := K) (f : K[T;T⁻¹]) :=
  have : IsDomain R := isDomain R K
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] := compatibleSMul R K
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).algebraMap_counit f

/-- The antipode of the rational multiplicative group is the restriction of the antipode of the
multiplicative group over `K`. -/
theorem coe_antipode (f : RationalLaurent R K) :
    ((HopfAlgebra.antipode R f : RationalLaurent R K) : K[T;T⁻¹]) =
      HopfAlgebra.antipode K (f : K[T;T⁻¹]) :=
  have : IsDomain R := isDomain R K
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] := compatibleSMul R K
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).coe_antipode_hopfAlgebra f

/-- The comultiplication of the rational multiplicative group maps to the comultiplication of the
multiplicative group over `K`. -/
theorem tensorSquareMap_comul (f : RationalLaurent R K) :
    Subalgebra.tensorSquareMap K (RationalLaurent R K) (Coalgebra.comul (R := R) f) =
      Coalgebra.comul (R := K) (f : K[T;T⁻¹]) :=
  have : IsDomain R := isDomain R K
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] := compatibleSMul R K
  (Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).tensorSquareMap_comul f

/-- **The characters of the rational multiplicative group are the powers of `t`.** -/
theorem isGroupLikeElem_iff (f : RationalLaurent R K) :
    IsGroupLikeElem R f ↔ ∃ n : ℤ, (f : K[T;T⁻¹]) = T n := by
  have : IsDomain R := isDomain R K
  have : TensorProduct.CompatibleSMul R K K[T;T⁻¹] K[T;T⁻¹] := compatibleSMul R K
  refine ((Subalgebra.isStableUnderHopfOps_counitPreimage R K K[T;T⁻¹]).isGroupLikeElem_coe_iff
    f).symm.trans ((AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one (R := K)).trans ?_)
  exact exists_congr fun n ↦ eq_comm

omit [IsFractionRing R K] in
/-- The Laurent monomial `t ^ n` lies in the coordinate ring of the rational multiplicative
group. -/
theorem T_mem (n : ℤ) : (T n : K[T;T⁻¹]) ∈ RationalLaurent R K :=
  (AddMonoidAlgebra.isGroupLikeElem_single_one n).mem_counitPreimage

/-- **The fibre of the rational multiplicative group in positive characteristic is trivial.** If the
fraction field `K` of `R` has characteristic zero and `k` is an `R`-algebra of characteristic
`ℓ > 0`, then the coordinate ring `k ⊗[R] RationalLaurent R K` of the fibre over `k` is `k`. -/
theorem algebraMap_tensor_bijective [CharZero K] (k : Type*) [CommRing k] [Algebra R k] (ℓ : ℕ)
    [NeZero ℓ] [CharP k ℓ] :
    Function.Bijective (algebraMap k (k ⊗[R] RationalLaurent R K)) :=
  Subalgebra.algebraMap_tensor_counitPreimage_bijective k (r := (ℓ : R))
    (by simpa using NeZero.ne ℓ) (by simp)

end RationalLaurent

end TauCeti
