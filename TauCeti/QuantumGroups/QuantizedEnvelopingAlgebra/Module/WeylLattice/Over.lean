/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Span.Semilinear
import TauCeti.Order.CompactlyGenerated

/-!
# The lattices `V_R(λ)` over a ring between `ℤ[v, v⁻¹]` and the field

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A`, and let `R` be a commutative ring with ring maps
`A → R → K`. The lattice `V_R(λ)` is the `R`-span of the Weyl lattice `V_A(λ)` in the highest-weight
module `V(λ)`. For `R = ℚ[v, v⁻¹]` it is the rational form used for global bases.

It is stable under Lusztig's integral form `U_A`, which contains the divided powers `eᵢ^(n)` and
`fᵢ^(n)` of Kashiwara's generators `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ`. Its piece of weight `μ` is the
`R`-span of `V_A(λ)_μ`. When `v` is not a root of unity this piece is finitely generated, and it is
free if `R` is a principal ideal domain which embeds into `K`.

For every `v`, `V_R(λ)` is the span over `R` of the words in the `Fᵢ^(n)` on the highest vector, and
also of the words in the `fᵢ^(n)`.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver`: the lattice `V_R(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_weylLatticeOver_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_le_iff`: membership and containment.
* `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_weylLatticeOver`: it is stable under `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_mem_weylLatticeOver`: a map `V(λ) → V(μ)` which is
  semilinear along `σ : K → K` and maps `V_A(λ)` into `V_A(μ)` also maps `V_R(λ)` into `V_R(μ)`, if
  `σ` preserves the image of `R` in `K`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_inf_weightSpace_eq_span`: its weight pieces.
* `TauCeti.QuantizedEnvelopingAlgebra.fg_weylLatticeOver_inf_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.free_weylLatticeOver_inf_weightSpace`: they are finitely
  generated, and free over a principal ideal domain.
* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_eq_wordLattice`: the description of `V_R(λ)`
  by the `Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_chevalleyTwist_weylLatticeOver`: the description of its
  image in the Chevalley twist of `V(λ)` by the `Eᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_eq_span_normalizedF`: the description of
  `V_R(λ)` by the `fᵢ^(n)`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

open LaurentPolynomial Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam mu : X}

local notation "v" => laurentParameter K

/-! ### The lattice over `R` -/

variable (R : Type*) [CommRing R] [Algebra R K]

variable (D K lam) in
/-- **The lattice `V_R(λ)`**, the `R`-span of the Weyl lattice `V_A(λ)` in `V(λ)`. -/
noncomputable def weylLatticeOver : Submodule R (IrreducibleIntegrable D v lam) :=
  Submodule.span R (weylLattice D K lam)

variable (D K lam) in
theorem weylLatticeOver_def : weylLatticeOver D K lam R = Submodule.span R (weylLattice D K lam) :=
  (rfl)

variable {R}

/-- The elements of `V_R(λ)` are the `R`-linear combinations of elements of `V_A(λ)`. -/
theorem mem_weylLatticeOver_iff {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLatticeOver D K lam R ↔ w ∈ Submodule.span R (weylLattice D K lam) := by
  rw [weylLatticeOver_def]

/-- An `R`-submodule contains `V_R(λ)` if and only if it contains `V_A(λ)`. -/
theorem weylLatticeOver_le_iff {N : Submodule R (IrreducibleIntegrable D v lam)} :
    weylLatticeOver D K lam R ≤ N ↔ ∀ w ∈ weylLattice D K lam, w ∈ N := by
  rw [weylLatticeOver_def, Submodule.span_le, Set.subset_def]
  simp only [SetLike.mem_coe]

/-- `V_A(λ)` is contained in `V_R(λ)`. -/
theorem mem_weylLatticeOver_of_mem_weylLattice {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLattice D K lam) : w ∈ weylLatticeOver D K lam R :=
  weylLatticeOver_le_iff.1 le_rfl w hw

@[simp]
theorem highestVector_mem_weylLatticeOver : highestVector D v lam ∈ weylLatticeOver D K lam R :=
  mem_weylLatticeOver_of_mem_weylLattice highestVector_mem_weylLattice

/-- `V_R(λ)` is stable under Lusztig's integral form. -/
theorem smul_mem_weylLatticeOver {x : QuantizedEnvelopingAlgebra D v} (hx : x ∈ integralForm D K)
    {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLatticeOver D K lam R) :
    x • w ∈ weylLatticeOver D K lam R := by
  rw [weylLatticeOver_def] at hw ⊢
  exact (Submodule.image_span_subset ((DistribSMul.toLinearMap K _ x).restrictScalars R) _ _).2
    (fun w hw => Submodule.subset_span (smul_mem_weylLattice hx hw)) (Set.mem_image_of_mem _ hw)

/-- Let `g : V(λ) → V(μ)` be semilinear along `σ : K → K`, where `σ` preserves the image of `R`. If
`g` maps `V_A(λ)` into `V_A(μ)`, then it maps `V_R(λ)` into `V_R(μ)`. -/
theorem map_mem_weylLatticeOver {σ : K →+* K}
    (hσ : ∀ r, σ (algebraMap R K r) ∈ (algebraMap R K).range)
    (g : IrreducibleIntegrable D v lam →ₛₗ[σ] IrreducibleIntegrable D v mu)
    (hg : ∀ w ∈ weylLattice D K lam, g w ∈ weylLattice D K mu) {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLatticeOver D K lam R) : g w ∈ weylLatticeOver D K mu R :=
  g.map_mem_of_mem_span hσ (fun w hw => mem_weylLatticeOver_of_mem_weylLattice (hg w hw))
    (mem_weylLatticeOver_iff.1 hw)

/-- `V_R(λ)` is the sum of the `R`-spans of the weight pieces of `V_A(λ)`. -/
theorem iSup_span_weylLatticeWeight :
    ⨆ mu, Submodule.span R (weylLatticeWeight D K lam mu : Set (IrreducibleIntegrable D v lam)) =
      weylLatticeOver D K lam R := by
  refine le_antisymm (iSup_le fun mu => Submodule.span_mono fun w hw =>
    (mem_weylLatticeWeight.1 hw).1) ?_
  rw [weylLatticeOver_def, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, ← Submodule.restrictScalars_mem ℤ[T;T⁻¹], ← iSup_weylLatticeWeight] at hw
  rw [SetLike.mem_coe]
  induction hw using Submodule.iSup_induction' with
  | mem mu w hw => exact Submodule.mem_iSup_of_mem mu (Submodule.subset_span hw)
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'

/-- **The piece of weight `μ` of `V_R(λ)` is the `R`-span of `V_A(λ)_μ`**, for every `v`. -/
theorem weylLatticeOver_inf_weightSpace_eq_span (mu : X) :
    weylLatticeOver D K lam R ⊓
        (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R =
      Submodule.span R (weylLatticeWeight D K lam mu) := by
  -- Weight spaces are joint eigenspaces of the `K_y`. Those of distinct characters of `Y` are
  -- independent, and weights with the same character have the same pieces.
  let c (nu : X) (y : Y) : K := v ^ D.pairing nu y
  let S (nu : X) : Submodule R (IrreducibleIntegrable D v lam) :=
    Submodule.span R (weylLatticeWeight D K lam nu)
  have hind := (Submodule.iSupIndep_restrictScalars_iff R).mpr
    (iSupIndep_iInf_eigenspace fun y =>
      DistribSMul.toLinearMap K (IrreducibleIntegrable D v lam) (k D v y))
  have hle (χ : Y → K) : ⨆ (nu) (_ : c nu = χ), S nu ≤ (⨅ y, End.eigenspace
      (DistribSMul.toLinearMap K (IrreducibleIntegrable D v lam) (k D v y))
        (χ y)).restrictScalars R := by
    refine iSup₂_le fun nu h => ?_
    rw [← h, ← weightSpace_eq_iInf_eigenspace]
    exact Submodule.span_le.2 fun w hw => (mem_weylLatticeWeight.1 hw).2
  have hS (nu : X) (h : c nu = c mu) : S nu ≤ S mu := by
    refine Submodule.span_mono fun w hw => ?_
    rw [SetLike.mem_coe, mem_weylLatticeWeight, mem_weightSpace] at hw ⊢
    exact ⟨hw.1, fun y => (hw.2 y).trans (congrArg (· • w) (congrFun h y))⟩
  have h := hind.iSup₂_inf_iSup_eq_iSup₂ hle (· = c mu)
  rw [iSup_iSup_eq_left, iSup_iSup_eq_left, iSup_comm] at h
  simp only [iSup_iSup_eq_right] at h
  rw [iSup_span_weylLatticeWeight, ← weightSpace_eq_iInf_eigenspace, inf_comm] at h
  exact h.trans (le_antisymm (iSup₂_le hS) (le_iSup₂_of_le mu rfl le_rfl))

variable [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R K]

/-- **`V_R(λ)` is the `R`-span of the words in the `Fᵢ^(n)` on `v_λ`**, for every `v`. -/
theorem weylLatticeOver_eq_wordLattice :
    weylLatticeOver D K lam R = wordLattice R (fun k : ι × ℕ =>
      Algebra.lsmul K K (IrreducibleIntegrable D v lam)
        (quantumDividedPower (v ^ D.symmetrizer k.1) (f D v k.1) k.2)) (highestVector D v lam) := by
  have := IsScalarTower.to₁₂₄ ℤ[T;T⁻¹] R K (IrreducibleIntegrable D v lam)
  rw [weylLatticeOver_def, ← Submodule.coe_restrictScalars ℤ[T;T⁻¹] (weylLattice D K lam),
    restrictScalars_weylLattice_eq_span D K lam, Submodule.span_span_of_tower, wordLattice_def]
  refine congrArg (fun g => Submodule.span R (Set.range g)) (funext fun l => ?_)
  rw [← Algebra.lsmul_apply K K, map_list_prod, List.map_map, Function.comp_def]

/-- The image of `V_R(λ)` in the Chevalley twist of `V(λ)` is the `R`-span of the words in the
`Eᵢ^(n)` on `v_λ`, for every `v`. -/
theorem map_chevalleyTwist_weylLatticeOver
    [Module R (ChevalleyTwist D v (IrreducibleIntegrable D v lam))]
    [IsScalarTower R K (ChevalleyTwist D v (IrreducibleIntegrable D v lam))] :
    (weylLatticeOver D K lam R).map
        ((chevalleyTwist D v (IrreducibleIntegrable D v lam)).toLinearMap.restrictScalars R) =
      wordLattice R (fun k : ι × ℕ =>
        Algebra.lsmul K K (ChevalleyTwist D v (IrreducibleIntegrable D v lam))
          (quantumDividedPower (v ^ D.symmetrizer k.1) (e D v k.1) k.2))
        (chevalleyTwist D v _ (highestVector D v lam)) := by
  rw [weylLatticeOver_eq_wordLattice]
  refine map_wordLattice _ fun k w => ?_
  rw [Algebra.lsmul_apply, Algebra.lsmul_apply, LinearEquiv.coe_toLinearMap, smul_chevalleyTwist,
    map_quantumDividedPower, chevalleyInvolution_e]

/-- **`V_R(λ)` is the `R`-span of the words in the `fᵢ^(n)` on `v_λ`**, for every `v`. -/
theorem weylLatticeOver_eq_span_normalizedF :
    weylLatticeOver D K lam R = Submodule.span R
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
          highestVector D v lam) := by
  have := IsScalarTower.to₁₂₄ ℤ[T;T⁻¹] R K (IrreducibleIntegrable D v lam)
  rw [weylLatticeOver_def, ← Submodule.coe_restrictScalars ℤ[T;T⁻¹] (weylLattice D K lam),
    restrictScalars_weylLattice_eq_span_normalizedF D K lam, Submodule.span_span_of_tower]

/-- The weight pieces of `V_R(λ)` are finitely generated, when `v` is not a root of unity. -/
theorem fg_weylLatticeOver_inf_weightSpace (hv : IsGenericQuantumParameter v) (mu : X) :
    (weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R).FG := by
  have := IsScalarTower.to₁₂₄ ℤ[T;T⁻¹] R K (IrreducibleIntegrable D v lam)
  rw [weylLatticeOver_inf_weightSpace_eq_span]
  exact (fg_weylLatticeWeight hv mu).span

/-- **The weight pieces of `V_R(λ)` are free** when `v` is not a root of unity and `R` is a
principal ideal ring which embeds into `K`, for instance `ℚ[v, v⁻¹]`. -/
theorem free_weylLatticeOver_inf_weightSpace [IsPrincipalIdealRing R]
    [FaithfulSMul R K] (hv : IsGenericQuantumParameter v) (mu : X) :
    Module.Free R ↥(weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
  have : Module.IsTorsionFree R (IrreducibleIntegrable D v lam) :=
    Module.IsTorsionFree.trans (R := K)
  have : Module.Finite R ↥(weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R) :=
    Module.Finite.iff_fg.2 (fg_weylLatticeOver_inf_weightSpace hv mu)
  exact Module.free_of_finite_type_torsion_free'

end TauCeti.QuantizedEnvelopingAlgebra
