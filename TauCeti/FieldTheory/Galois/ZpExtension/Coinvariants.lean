/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension.ConjugationModule
public import TauCeti.FieldTheory.Galois.ZpExtension.LayerGenerator
public import TauCeti.RepresentationTheory.Coinvariants.Procyclic
public import TauCeti.RingTheory.Iwasawa.LayerOperators

/-!
# Coinvariants at the layers of a ℤₚ-extension

For a compact Hausdorff module with continuous action, the relations for `Γₙ` form the
closed image of the single operator `γ^(p^n) - 1`. In the coordinate `X = γ - 1` this
identifies the kernel of the quotient map with `ωₙ M`, without any finite generation
condition on the module.

See R. Sharifi, *Iwasawa Theory*, Lemma 2.4.4.
-/

public section

open scoped IsMulCommutative PowerSeries.WithPiTopology Pointwise
open TauCeti.completedGroupAlgebra Representation

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L) {γ : Gal(L/K)}
  (hγ : (Subgroup.closure ({γ} : Set Gal(L/K))).topologicalClosure = ⊤)

include hγ

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [ContinuousSub M]

/-- On a compact module the relations defining layer coinvariants are exactly the image
of the generator difference. Compactness makes this image closed. -/
theorem coinvariantsKer_layerSubgroup_eq_range {R : Type*} [CommRing R] [Module R M]
    (ρ : Representation R Gal(L/K) M)
    (hρ : Continuous fun x : Gal(L/K) × M ↦ ρ x.1 x.2) (n : ℕ) :
    Coinvariants.ker (ρ.comp (E.layerSubgroup n).toSubgroup.subtype) =
      LinearMap.range (ρ (γ ^ p ^ n) - LinearMap.id) :=
  ρ.coinvariantsKer_comp_subtype_eq_range_of_isClosed
    (fun x ↦ hρ.comp (continuous_id.prodMk (continuous_const (y := x))))
    (E.closure_zpowers_pow_eq_layerSubgroup hγ n)
    (isCompact_range ((hρ.comp (continuous_const.prodMk continuous_id)).sub
      continuous_id)).isClosed

omit hγ in
/-- Algebraic and Hausdorff coinvariants agree at every layer of the tower. -/
theorem isClosed_coinvariantsKer_layerSubgroup {R : Type*} [CommRing R] [Module R M]
    (ρ : Representation R Gal(L/K) M) (hρ : Continuous fun x : Gal(L/K) × M ↦ ρ x.1 x.2)
    (n : ℕ) :
    IsClosed (Coinvariants.ker (ρ.comp (E.layerSubgroup n).toSubgroup.subtype) : Set M) := by
  have hgen := topologicalClosure_closure_image_eq_top (topologicallyGenerates_ofAdd_one_padicInt p)
    (f := E.galEquiv.symm.toMonoidHom) E.galEquiv.symm.continuous
    E.galEquiv.symm.surjective.denseRange
  rw [Set.image_singleton] at hgen
  rw [E.coinvariantsKer_layerSubgroup_eq_range hgen ρ hρ, LinearMap.coe_range]
  exact (isCompact_range ((hρ.comp (continuous_const.prodMk continuous_id)).sub
    continuous_id)).isClosed

/-- In the coordinate where `1 + X` acts by `γ`, taking `Γₙ`-coinvariants amounts to
quotienting by `ωₙ M`. The scalar multiple on the right is taken in the lattice of p-adic
submodules, so the two sides live in the same module. -/
theorem coinvariantsKer_layerSubgroup_eq_smul
    [Module ℤ_[p] M] [Module (PowerSeries ℤ_[p]) M]
    [SMulCommClass (PowerSeries ℤ_[p]) ℤ_[p] M]
    (ρ : Representation ℤ_[p] Gal(L/K) M) (hρ : Continuous fun x : Gal(L/K) × M ↦ ρ x.1 x.2)
    (hX : ∀ x, (1 + PowerSeries.X : PowerSeries ℤ_[p]) • x = ρ γ x) (n : ℕ) :
    Coinvariants.ker (ρ.comp (E.layerSubgroup n).toSubgroup.subtype) =
      (Iwasawa.growthTransition p ℤ_[p] 0 n : PowerSeries ℤ_[p]) •
        (⊤ : Submodule ℤ_[p] M) := by
  have hgen : Module.toModuleEnd ℤ_[p] M (1 + PowerSeries.X : PowerSeries ℤ_[p]) = ρ γ :=
    LinearMap.ext hX
  rw [E.coinvariantsKer_layerSubgroup_eq_range hγ ρ hρ, Iwasawa.growthTransition_zero_left,
    Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X, map_pow, ← hgen, ← map_pow]
  ext x
  simp only [LinearMap.mem_range, LinearMap.sub_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply, LinearMap.id_apply, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and, sub_smul, one_smul]

variable {F : Type*} [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
  [Normal K F] [IsMulCommutative Gal(F/L)] (hX : IsProP p Gal(F/L))

/-- For an abelian pro-p relative Galois group `M`, the kernel defining the arithmetic
layer coinvariants is exactly `ωₙ M` under the completed conjugation action. -/
theorem coinvariantsKer_arithmeticRepresentation (n : ℕ) :
    letI := E.isAbelianGalois
    letI := Normal.tower_top_of_normal K L F
    letI := hX.module
    letI := E.arithmeticPowerSeriesAction hX hγ
    letI := E.isScalarTower_arithmeticPowerSeriesAction hX hγ
    Coinvariants.ker ((arithmeticRepresentation K L F hX).comp
      (E.layerSubgroup n).toSubgroup.subtype) =
      (Iwasawa.growthTransition p ℤ_[p] 0 n : PowerSeries ℤ_[p]) •
        (⊤ : Submodule ℤ_[p] (Additive Gal(F/L))) := by
  let := E.isAbelianGalois
  have := E.infinite_gal
  let := Normal.tower_top_of_normal K L F
  let := hX.module
  let := arithmeticCompletedAction K L F hX
  have := continuousSMul_arithmeticCompletedAction K L F hX
  let := E.arithmeticPowerSeriesAction hX hγ
  have := E.isScalarTower_arithmeticPowerSeriesAction hX hγ
  refine E.coinvariantsKer_layerSubgroup_eq_smul hγ (arithmeticRepresentation K L F hX) ?_ ?_ n
  · simp only [arithmeticRepresentation_apply]
    exact ((continuous_of ℤ_[p] Gal(L/K)).comp continuous_fst).smul continuous_snd
  · intro x
    rw [arithmeticPowerSeriesAction_smul, powerSeriesCoordinate_one_add_X,
      arithmeticRepresentation_apply]

end TauCeti.ZpExtension
