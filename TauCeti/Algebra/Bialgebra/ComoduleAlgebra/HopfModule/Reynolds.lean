/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import TauCeti.LinearAlgebra.Projection.IdealSMul

/-!
# Coinvariants of relative Hopf modules for a normalized left cointegral

Let `H` be a bialgebra over `R` with a left cointegral `I : H →ₗ[R] R` such that `I 1 = 1`, let
`A` be an `H`-comodule algebra and let `B` be a commutative algebra acting on `A` by coinvariants.
This file shows that taking the coinvariants of a relative Hopf module commutes with every base
change over `B`, without any flatness hypothesis. A linearly reductive bialgebra over a field has
such a cointegral. For commutative `H` and `A` this case describes a linearly reductive group
acting on an affine scheme `Spec A` over `Spec B`.

## Main declarations

* `TauCeti.IsRelativeHopfModule.cointegralAverage`: the average `n ↦ ∑ I(n₁) n₀` of the coaction
  of a relative Hopf module, as a `B`-linear map into the coinvariants. Since `I 1 = 1`, it is
  onto (`TauCeti.IsRelativeHopfModule.range_cointegralAverage`).
* `TauCeti.IsRelativeHopfModule.range_lTensor_coinvariants_subtype` and
  `TauCeti.IsRelativeHopfModule.lTensor_coinvariants_subtype_injective`: for a `B`-module `M`, the
  natural map `M ⊗[B] N^{co H} → M ⊗[B] N` is injective, and its image consists of the
  coinvariants of `M ⊗[B] N`.
* `TauCeti.IsRelativeHopfModule.smul_top_inf_coinvariants`: `J N ∩ N^{co H} = J N^{co H}` for an
  ideal `J` of `B`.
* `TauCeti.Coalgebra.IsLinearlyReductive.reynoldsHopfModule`: the Reynolds operator of a relative
  Hopf module over a linearly reductive bialgebra. The three results above are restated for it.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
* S. Mukai, *An Introduction to Invariants and Moduli*, Cambridge University Press (2003), §4.3.
-/

public section

open scoped TensorProduct

namespace TauCeti

open Comodule

universe u v

namespace IsRelativeHopfModule

section Coinvariants

variable {R H A B N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N] [CommSemiring B] [Algebra R B] [Algebra B A]
  [Module B N] [IsScalarTower B A N] [IsScalarTower R B N]
  (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A)
  {I : H →ₗ[R] R}

/-- Contracting the coaction of a relative Hopf module against a functional `I`, as a `B`-linear
map, is the component of the coaction along `I`. -/
private theorem rid_lTensor_coactLinearMap (I : H →ₗ[R] R) (n : N) :
    TensorProduct.AlgebraTensorModule.rid R B N
        (TensorProduct.AlgebraTensorModule.lTensor B N I (coactLinearMap B N hB n)) =
      coactComponent I n := by
  have h : ∀ y : N ⊗[R] H,
      TensorProduct.AlgebraTensorModule.rid R B N
          (TensorProduct.AlgebraTensorModule.lTensor B N I y) =
        TensorProduct.rid R N (I.lTensor N y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul m h => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, coactLinearMap_apply, coactComponent_apply, LinearMap.tensorComponent_def,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

variable (B N) in
/-- The average `n ↦ ∑ I(n₁) n₀` of the coaction of a relative Hopf module `N` against a left
cointegral `I`, as a `B`-linear map into the coinvariants, for an algebra `B` acting on `A` by
coinvariants. If `I 1 = 1`, it fixes the coinvariants (`cointegralAverage_apply_coe`), so it is a
projection onto them. -/
noncomputable def cointegralAverage (hI : IsLeftCointegral I) :
    N →ₗ[B] coinvariants B N hB :=
  LinearMap.codRestrict (coinvariants B N hB)
    ((TensorProduct.AlgebraTensorModule.rid R B N).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.lTensor B N I ∘ₗ coactLinearMap B N hB)
    fun n ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        rid_lTensor_coactLinearMap hB, mem_coinvariants]
      exact mem_fixedSubcomodule.mp (hI.coactComponent_mem_fixedSubcomodule n)

/-- The underlying element of `cointegralAverage` is the component of the coaction along `I`. -/
@[simp]
theorem coe_cointegralAverage_apply (hI : IsLeftCointegral I) (n : N) :
    (cointegralAverage B N hB hI n : N) = coactComponent I n :=
  rid_lTensor_coactLinearMap hB I n

/-- The average against a normalized left cointegral fixes the coinvariants. -/
@[simp]
theorem cointegralAverage_apply_coe (hI : IsLeftCointegral I) (h1 : I 1 = 1)
    (n : coinvariants B N hB) : cointegralAverage B N hB hI n = n :=
  Subtype.ext <| (coe_cointegralAverage_apply hB hI (n : N)).trans <|
    (hI.isProj_coactComponent h1 N).map_id _ <| mem_fixedSubcomodule.mpr <|
      (mem_coinvariants hB).mp n.property

/-- The average against a normalized left cointegral is onto the coinvariants. -/
@[simp]
theorem range_cointegralAverage (hI : IsLeftCointegral I) (h1 : I 1 = 1) :
    LinearMap.range (cointegralAverage B N hB hI) = ⊤ :=
  LinearMap.range_eq_top.mpr fun n ↦ ⟨n, cointegralAverage_apply_coe hB hI h1 n⟩

variable (M : Type*) [AddCommMonoid M] [Module B M]

/-- For a `B`-module `M`, the natural map `M ⊗[B] N^{co H} → M ⊗[B] N` is injective. -/
theorem lTensor_coinvariants_subtype_injective (hI : IsLeftCointegral I) (h1 : I 1 = 1) :
    Function.Injective ((coinvariants B N hB).subtype.lTensor M) := by
  have h : cointegralAverage B N hB hI ∘ₗ (coinvariants B N hB).subtype = LinearMap.id :=
    LinearMap.ext fun n ↦ cointegralAverage_apply_coe hB hI h1 n
  refine Function.LeftInverse.injective (g := (cointegralAverage B N hB hI).lTensor M)
    fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- **Coinvariants commute with base change.** For a `B`-module `M`, the image of
`M ⊗[B] N^{co H} → M ⊗[B] N` consists of the elements on which the coaction of `N` is trivial. -/
theorem range_lTensor_coinvariants_subtype (hI : IsLeftCointegral I) (h1 : I 1 = 1) :
    LinearMap.range ((coinvariants B N hB).subtype.lTensor M) =
      LinearMap.eqLocus ((coactLinearMap B N hB).lTensor M)
        (((TensorProduct.AlgebraTensorModule.mk R B N H).flip 1).lTensor M) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have h : coactLinearMap B N hB ∘ₗ (coinvariants B N hB).subtype =
        (TensorProduct.AlgebraTensorModule.mk R B N H).flip 1 ∘ₗ
          (coinvariants B N hB).subtype :=
      LinearMap.ext fun n ↦ by
        simpa using (mem_coinvariants hB).mp n.property
    rw [LinearMap.mem_eqLocus, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h]
  · intro x hx
    let c : N ⊗[R] H →ₗ[B] N :=
      (TensorProduct.AlgebraTensorModule.rid R B N).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor B N I
    have hδ : (coinvariants B N hB).subtype ∘ₗ cointegralAverage B N hB hI =
        c ∘ₗ coactLinearMap B N hB :=
      LinearMap.ext fun n ↦
        (coe_cointegralAverage_apply hB hI n).trans (rid_lTensor_coactLinearMap hB I n).symm
    have hι : c ∘ₗ (TensorProduct.AlgebraTensorModule.mk R B N H).flip 1 = LinearMap.id :=
      LinearMap.ext fun n ↦ by simp [c, h1]
    refine ⟨(cointegralAverage B N hB hI).lTensor M x, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hδ, LinearMap.lTensor_comp,
      LinearMap.comp_apply, LinearMap.mem_eqLocus.mp hx, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hι, LinearMap.lTensor_id, LinearMap.id_apply]

/-- For an ideal `J` of `B`, the coinvariants in `J N` are `J N^{co H}`. -/
theorem smul_top_inf_coinvariants (hI : IsLeftCointegral I) (h1 : I 1 = 1) (J : Ideal B) :
    J • (⊤ : Submodule B N) ⊓ coinvariants B N hB = J • coinvariants B N hB :=
  LinearMap.IsProj.smul_top_inf_eq_smul
    (f := (coinvariants B N hB).subtype ∘ₗ cointegralAverage B N hB hI)
    ⟨fun n ↦ (cointegralAverage B N hB hI n).property, fun n hn ↦
      congrArg Subtype.val (cointegralAverage_apply_coe hB hI h1 ⟨n, hn⟩)⟩ J

end Coinvariants

end IsRelativeHopfModule

namespace Coalgebra.IsLinearlyReductive

open IsRelativeHopfModule

section Coinvariants

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : IsLinearlyReductive.{u, v, u} k H)
  {A B N : Type*} [Semiring A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N] [CommSemiring B] [Algebra k B] [Algebra B A]
  [Module B N] [IsScalarTower B A N] [IsScalarTower k B N]
  (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants k H A)

variable (B N) in
/-- The **Reynolds operator** of a relative Hopf module `N`, as a `B`-linear map onto the
coinvariants, for an algebra `B` acting on `A` by coinvariants. -/
noncomputable def reynoldsHopfModule : N →ₗ[B] coinvariants B N hB :=
  cointegralAverage B N hB
    (isLeftCointegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)

/-- The underlying element of `reynoldsHopfModule` is given by the Reynolds operator. -/
@[simp]
theorem coe_reynoldsHopfModule_apply (n : N) :
    (hH.reynoldsHopfModule B N hB n : N) = hH.reynolds N n :=
  (coe_cointegralAverage_apply hB (isLeftCointegral_sweedlerIntegral _) n).trans
    (hH.reynolds_apply n).symm

/-- The Reynolds operator of a relative Hopf module fixes the coinvariants. -/
@[simp]
theorem reynoldsHopfModule_apply_coe (n : coinvariants B N hB) :
    hH.reynoldsHopfModule B N hB n = n :=
  cointegralAverage_apply_coe hB (isLeftCointegral_sweedlerIntegral _) (sweedlerIntegral_one _) n

/-- The Reynolds operator of a relative Hopf module is onto the coinvariants. -/
@[simp]
theorem range_reynoldsHopfModule : LinearMap.range (hH.reynoldsHopfModule B N hB) = ⊤ :=
  range_cointegralAverage hB (isLeftCointegral_sweedlerIntegral _) (sweedlerIntegral_one _)

variable (M : Type*) [AddCommMonoid M] [Module B M]

include hH in
/-- For a `B`-module `M`, the natural map `M ⊗[B] N^{co H} → M ⊗[B] N` is injective. -/
theorem lTensor_coinvariants_subtype_injective :
    Function.Injective ((coinvariants B N hB).subtype.lTensor M) :=
  IsRelativeHopfModule.lTensor_coinvariants_subtype_injective hB M
    (isLeftCointegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    (sweedlerIntegral_one _)

include hH in
/-- **Coinvariants commute with base change.** For a `B`-module `M`, the image of
`M ⊗[B] N^{co H} → M ⊗[B] N` consists of the elements on which the coaction of `N` is trivial. -/
theorem range_lTensor_coinvariants_subtype :
    LinearMap.range ((coinvariants B N hB).subtype.lTensor M) =
      LinearMap.eqLocus ((coactLinearMap B N hB).lTensor M)
        (((TensorProduct.AlgebraTensorModule.mk k B N H).flip 1).lTensor M) :=
  IsRelativeHopfModule.range_lTensor_coinvariants_subtype hB M
    (isLeftCointegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    (sweedlerIntegral_one _)

include hH in
/-- For an ideal `J` of `B`, the coinvariants in `J N` are `J N^{co H}`. -/
theorem smul_top_inf_coinvariants (J : Ideal B) :
    J • (⊤ : Submodule B N) ⊓ coinvariants B N hB = J • coinvariants B N hB :=
  IsRelativeHopfModule.smul_top_inf_coinvariants hB
    (isLeftCointegral_sweedlerIntegral hH.sSup_simpleCoefficientSubmodules_eq_top)
    (sweedlerIntegral_one _) J

end Coinvariants

end Coalgebra.IsLinearlyReductive

end TauCeti
