/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.Algebra.Lie.Cohomology.Cup
public import TauCeti.Algebra.Lie.Cohomology.Relative.Map
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# The cup product on relative Lie algebra cohomology

Let `L` be a Lie algebra over a commutative ring `R` and `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃` a pairing of
`L`-modules on which `L` acts by derivations, `⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆`. The paired
wedge `AlternatingMap.pairedWedge μ φ ψ` of a `p`-cochain and a `q`-cochain is a
`(p + q)`-cochain, and it obeys the graded Leibniz rule
`TauCeti.LieModule.Cohomology.d_pairedWedge`. This file shows that the paired wedge preserves the
relative cochains of a pair `(L, H)` and the `K`-equivariant relative cochains of a pair `(𝔤, K)`,
and descends it to a bilinear cup product on relative cohomology,
`H^p(L, H; M₁) × H^q(L, H; M₂) → H^n(L, H; M₃)` for `p + q = n`, and likewise on the cohomology
`H^p(𝔤, K; M)` of the equivariant relative complexes.

Both complexes are subcomplexes of the Chevalley–Eilenberg complex, so the cup product is built once
for families of subcomplexes stable under the reindexed paired wedge
(`TauCeti.LieModule.Cohomology.cochainSubcomplexCup`), from the general product on the cohomology
of cochain complexes of modules, `TauCeti.CochainComplex.moduleCatHomologyMap₂`. On classes of
cocycles it is the class of the paired wedge of representatives
(`TauCeti.LieModule.Cohomology.cochainSubcomplexCup_homologyπ`). A `0`-cocycle whose value is a
unit for the pairing gives a unit class, and maps of pairs together with coefficient maps
intertwining the pairings respect the cup product
(`TauCeti.LieModule.Cohomology.relativeCohomologyMap_relativeCup`,
`TauCeti.LieModule.Cohomology.equivariantRelativeCohomologyMap_equivariantRelativeCup`).
This is the multiplicative structure on relative Lie algebra cohomology, for instance on the
cohomology of invariant differential forms on a symmetric space.

## Main definitions

* `TauCeti.LieModule.Cohomology.cochainSubcomplexCupCochain`: the cup product of cochains of
  subcomplexes stable under the reindexed paired wedge.
* `TauCeti.LieModule.Cohomology.cochainSubcomplexCup`: the cup product on their cohomology.
* `TauCeti.LieModule.Cohomology.relativeCup`: the cup product on `H^•(L, H; -)`.
* `TauCeti.LieModule.Cohomology.equivariantRelativeCup`: the cup product on the cohomology of the
  `K`-equivariant relative complexes.

## Main results

* `TauCeti.LieModule.Cohomology.pairedWedge_mem_relativeCochains`,
  `TauCeti.LieModule.Cohomology.pairedWedge_mem_equivariantRelativeCochains`: the paired wedge
  preserves relative and equivariant relative cochains.
* `TauCeti.LieModule.Cohomology.d_cochainSubcomplexCupCochain`: the graded Leibniz rule for the
  cup product of cochains of subcomplexes.
* `TauCeti.LieModule.Cohomology.cochainSubcomplexCup_homologyπ`: the cup product of the classes of
  two cocycles is the class of their paired wedge.
* `TauCeti.LieModule.Cohomology.cochainSubcomplexCup_unit_left`,
  `TauCeti.LieModule.Cohomology.cochainSubcomplexCup_unit_right`: units.
* `TauCeti.LieModule.Cohomology.homologyMap_cochainSubcomplexCup`: naturality under maps of Lie
  algebras and coefficients.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of Lie algebras*, Ann. of Math. 57 (1953), 591–603.
* A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, second edition, Mathematical Surveys and Monographs 67, American
  Mathematical Society, 2000, §I.1.
* C. Wockel, *Topological group cohomology of Lie groups and Chern–Weil theory for compact
  symmetric spaces*, §3.
-/

public section

open AlternatingMap CategoryTheory HomologicalComplex

namespace TauCeti.LieModule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {L L' : Type v} [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  {M₁ M₂ M₃ : Type w} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-! ### The cup product on the cohomology of subcomplexes -/

section Subcomplex

variable {S₁ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₁)}
  {S₂ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₂)}
  {S₃ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₃)}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
    φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₃ n)

/-- The cup product of a `p`-cochain of the subcomplex `S₁` with a `q`-cochain of `S₂`, for
`p + q = n`: their paired wedge along `μ`, reindexed to `n` arguments, as an `n`-cochain of a
subcomplex `S₃` stable under it. -/
noncomputable def cochainSubcomplexCupCochain (p q n : ℕ) (h : p + q = n) :
    S₁ p →ₗ[R] S₂ q →ₗ[R] S₃ n :=
  LinearMap.mk₂ R
    (fun φ ψ ↦ ⟨(pairedWedge μ φ.val ψ.val).domDomCongr (finCongr h), hS h φ.property ψ.property⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)

@[simp]
theorem coe_cochainSubcomplexCupCochain {p q n : ℕ} (h : p + q = n) (φ : S₁ p) (ψ : S₂ q) :
    (cochainSubcomplexCupCochain μ hS p q n h φ ψ : L [⋀^Fin n]→ₗ[R] M₃) =
      (pairedWedge μ (φ : L [⋀^Fin p]→ₗ[R] M₁) ψ).domDomCongr (finCongr h) :=
  (rfl)

/-- A `0`-cochain whose value is a left unit for a pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₂` is a left
unit for the cup product of cochains. -/
theorem cochainSubcomplexCupCochain_unit_left (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₂)
    (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
      φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₂ n) (e : S₁ 0)
    (heμ : ∀ m, μ ((e : L [⋀^Fin 0]→ₗ[R] M₁) ![]) m = m) {q : ℕ} (ψ : S₂ q) :
    cochainSubcomplexCupCochain μ hS 0 q q (zero_add q) e ψ = ψ := by
  ext v
  simp [pairedWedge_fin_zero_left, heμ]

/-- A `0`-cochain whose value is a right unit for a pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₁` is a right
unit for the cup product of cochains. -/
theorem cochainSubcomplexCupCochain_unit_right (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₁)
    (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
      φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₁ n) (e : S₂ 0)
    (heμ : ∀ m, μ m ((e : L [⋀^Fin 0]→ₗ[R] M₂) ![]) = m) {p : ℕ} (φ : S₁ p) :
    cochainSubcomplexCupCochain μ hS p 0 p (add_zero p) φ e = φ := by
  ext v
  simp [pairedWedge_fin_zero_right, heμ]

variable [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃]
  {hS₁ : ∀ n, ∀ ω ∈ S₁ n, d R L M₁ n ω ∈ S₁ (n + 1)}
  {hS₂ : ∀ n, ∀ ω ∈ S₂ n, d R L M₂ n ω ∈ S₂ (n + 1)}
  {hS₃ : ∀ n, ∀ ω ∈ S₃ n, d R L M₃ n ω ∈ S₃ (n + 1)}
  (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆)

include hμ in
/-- **The graded Leibniz rule** for the cup product of cochains of subcomplexes,
`d (φ ∧ ψ) = d φ ∧ ψ + (-1) ^ p • φ ∧ d ψ`, from the Leibniz rule
`TauCeti.LieModule.Cohomology.d_pairedWedge` of the ambient Chevalley–Eilenberg complex. -/
theorem cochainSubcomplexD_cochainSubcomplexCupCochain (p q n : ℕ) (h : p + q = n) (φ : S₁ p)
    (ψ : S₂ q) :
    cochainSubcomplexD S₃ hS₃ n (cochainSubcomplexCupCochain μ hS p q n h φ ψ) =
      cochainSubcomplexCupCochain μ hS (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h)) (cochainSubcomplexD S₁ hS₁ p φ) ψ +
        (-1 : ℤ) ^ p • cochainSubcomplexCupCochain μ hS p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) φ (cochainSubcomplexD S₂ hS₂ q ψ) := by
  refine Subtype.ext ?_
  simp only [coe_cochainSubcomplexD, coe_cochainSubcomplexCupCochain, Submodule.coe_add,
    Submodule.coe_smul_of_tower, d_domDomCongr_finCongr, d_pairedWedge μ hμ, domDomCongr_add,
    domDomCongr_smul, domDomCongr_finCongr_domDomCongr_finCongr]

include hμ in
/-- The graded Leibniz rule `cochainSubcomplexD_cochainSubcomplexCupCochain`, stated with the
differentials of the cochain complexes, as `TauCeti.CochainComplex.moduleCatHomologyMap₂` takes
it. -/
theorem d_cochainSubcomplexCupCochain (p q n : ℕ) (h : p + q = n) (φ : S₁ p) (ψ : S₂ q) :
    ((cochainSubcomplex S₃ hS₃).d n (n + 1)).hom (cochainSubcomplexCupCochain μ hS p q n h φ ψ) =
      cochainSubcomplexCupCochain μ hS (p + 1) q (n + 1)
          ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((cochainSubcomplex S₁ hS₁).d p (p + 1)).hom φ) ψ +
        (-1 : ℤ) ^ p • cochainSubcomplexCupCochain μ hS p (q + 1) (n + 1)
          ((Nat.add_succ p q).trans (congrArg Nat.succ h)) φ
          (((cochainSubcomplex S₂ hS₂).d q (q + 1)).hom ψ) := by
  simp only [cochainSubcomplex_d_succ]
  -- `ModuleCat.Hom.hom (ModuleCat.ofHom f)` is `f` by definition; `ModuleCat.hom_ofHom` does not
  -- apply syntactically because the carriers are `(cochainSubcomplex S hS).X n`, not `S n`.
  exact cochainSubcomplexD_cochainSubcomplexCupCochain μ hS hμ p q n h φ ψ

/-- **The cup product on the cohomology of subcomplexes** of the Chevalley–Eilenberg complex
stable under the reindexed paired wedge: `H^p(S₁) × H^q(S₂) → H^n(S₃)` for `p + q = n`, the class
of the paired wedge of representing cocycles (`cochainSubcomplexCup_homologyπ`). -/
noncomputable def cochainSubcomplexCup (p q n : ℕ) (h : p + q = n) :
    (cochainSubcomplex S₁ hS₁).homology p →ₗ[R] (cochainSubcomplex S₂ hS₂).homology q →ₗ[R]
      (cochainSubcomplex S₃ hS₃).homology n :=
  CochainComplex.moduleCatHomologyMap₂ (cochainSubcomplexCupCochain μ hS)
    (d_cochainSubcomplexCupCochain μ hS hμ) p q n h

/-- The cup product on the cohomology of subcomplexes is the general product on cohomology
`TauCeti.CochainComplex.moduleCatHomologyMap₂` of the cup product of cochains. -/
theorem cochainSubcomplexCup_def (p q n : ℕ) (h : p + q = n) :
    cochainSubcomplexCup (hS₁ := hS₁) (hS₂ := hS₂) (hS₃ := hS₃) μ hS hμ p q n h =
      CochainComplex.moduleCatHomologyMap₂ (cochainSubcomplexCupCochain μ hS)
        (d_cochainSubcomplexCupCochain μ hS hμ) p q n h :=
  (rfl)

/-- The cup product of the classes of two cocycles is the class of their product. -/
@[simp]
theorem cochainSubcomplexCup_homologyπ {p q n : ℕ} (h : p + q = n)
    (a : (cochainSubcomplex S₁ hS₁).cycles p) (b : (cochainSubcomplex S₂ hS₂).cycles q) :
    cochainSubcomplexCup μ hS hμ p q n h (((cochainSubcomplex S₁ hS₁).homologyπ p).hom a)
        (((cochainSubcomplex S₂ hS₂).homologyπ q).hom b) =
      (cochainSubcomplex S₃ hS₃).homologyπ n
        (CochainComplex.moduleCatCyclesMap₂ (cochainSubcomplexCupCochain μ hS)
          (d_cochainSubcomplexCupCochain μ hS hμ) p q n h a b) :=
  CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- The cup product of the classes of two cocycles, given as cochains of the subcomplexes, is the
class of their cup product, the reindexed paired wedge. -/
theorem cochainSubcomplexCup_homologyπ_moduleCatCyclesMk {p q n : ℕ} (h : p + q = n)
    (φ : S₁ p) (hφ : d R L M₁ p φ = 0) (ψ : S₂ q) (hψ : d R L M₂ q ψ = 0) :
    cochainSubcomplexCup μ hS hμ p q n h
        (((cochainSubcomplex S₁ hS₁).homologyπ p).hom
          ((cochainSubcomplex S₁ hS₁).moduleCatCyclesMk φ (p + 1) (by simp)
            (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply S₁ hS₁ p φ).trans hφ))))
        (((cochainSubcomplex S₂ hS₂).homologyπ q).hom
          ((cochainSubcomplex S₂ hS₂).moduleCatCyclesMk ψ (q + 1) (by simp)
            (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply S₂ hS₂ q ψ).trans hψ)))) =
      (cochainSubcomplex S₃ hS₃).homologyπ n
        ((cochainSubcomplex S₃ hS₃).moduleCatCyclesMk
          (cochainSubcomplexCupCochain μ hS p q n h φ ψ) (n + 1) (by simp)
          (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply S₃ hS₃ n _).trans
            (by
              rw [coe_cochainSubcomplexCupCochain, d_domDomCongr_finCongr,
                d_pairedWedge_eq_zero μ hμ hφ hψ, domDomCongr_zero]
              exact (ZeroMemClass.coe_zero (S₃ (n + 1))).symm)))) :=
  CochainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk _ _ h _ _ _ _ _ _ _ _

/-- **Left unit.** The class of a `0`-cocycle `e` of `S₁` whose value is a left unit for a
pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₂` is a left unit for the cup product. -/
theorem cochainSubcomplexCup_unit_left (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₂)
    (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
      φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₂ n)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) (e : S₁ 0)
    (he : d R L M₁ 0 e = 0) (heμ : ∀ m, μ ((e : L [⋀^Fin 0]→ₗ[R] M₁) ![]) m = m) {q : ℕ}
    (β : (cochainSubcomplex S₂ hS₂).homology q) :
    cochainSubcomplexCup μ hS hμ 0 q q (zero_add q)
        (((cochainSubcomplex S₁ hS₁).homologyπ 0).hom
          ((cochainSubcomplex S₁ hS₁).moduleCatCyclesMk e 1 (by simp)
            (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply S₁ hS₁ 0 e).trans he)))) β =
      β :=
  CochainComplex.moduleCatHomologyMap₂_unit_left (K₁ := cochainSubcomplex S₁ hS₁)
    (K₂ := cochainSubcomplex S₂ hS₂) (cochainSubcomplexCupCochain μ hS)
    (d_cochainSubcomplexCupCochain μ hS hμ) e _
    (fun ψ ↦ cochainSubcomplexCupCochain_unit_left μ hS e heμ ψ) β

/-- **Right unit.** The class of a `0`-cocycle `e` of `S₂` whose value is a right unit for a
pairing `μ : M₁ →ₗ[R] M₂ →ₗ[R] M₁` is a right unit for the cup product. -/
theorem cochainSubcomplexCup_unit_right (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₁)
    (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
      φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₁ n)
    (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆) (e : S₂ 0)
    (he : d R L M₂ 0 e = 0) (heμ : ∀ m, μ m ((e : L [⋀^Fin 0]→ₗ[R] M₂) ![]) = m) {p : ℕ}
    (α : (cochainSubcomplex S₁ hS₁).homology p) :
    cochainSubcomplexCup μ hS hμ p 0 p (add_zero p) α
        (((cochainSubcomplex S₂ hS₂).homologyπ 0).hom
          ((cochainSubcomplex S₂ hS₂).moduleCatCyclesMk e 1 (by simp)
            (Subtype.ext ((coe_cochainSubcomplex_d_succ_apply S₂ hS₂ 0 e).trans he)))) =
      α :=
  CochainComplex.moduleCatHomologyMap₂_unit_right (K₁ := cochainSubcomplex S₁ hS₁)
    (K₂ := cochainSubcomplex S₂ hS₂) (cochainSubcomplexCupCochain μ hS)
    (d_cochainSubcomplexCupCochain μ hS hμ) e _
    (fun φ ↦ cochainSubcomplexCupCochain_unit_right μ hS e heμ φ) α

end Subcomplex

section Naturality

variable [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃]
  {N₁ N₂ N₃ : Type w} [AddCommGroup N₁] [Module R N₁] [LieRingModule L' N₁] [LieModule R L' N₁]
  [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
  [AddCommGroup N₃] [Module R N₃] [LieRingModule L' N₃] [LieModule R L' N₃]
  {S₁ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₁)} {S₂ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₂)}
  {S₃ : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] M₃)}
  {hS₁ : ∀ n, ∀ ω ∈ S₁ n, d R L M₁ n ω ∈ S₁ (n + 1)}
  {hS₂ : ∀ n, ∀ ω ∈ S₂ n, d R L M₂ n ω ∈ S₂ (n + 1)}
  {hS₃ : ∀ n, ∀ ω ∈ S₃ n, d R L M₃ n ω ∈ S₃ (n + 1)}
  {T₁ : ∀ n, Submodule R (L' [⋀^Fin n]→ₗ[R] N₁)} {T₂ : ∀ n, Submodule R (L' [⋀^Fin n]→ₗ[R] N₂)}
  {T₃ : ∀ n, Submodule R (L' [⋀^Fin n]→ₗ[R] N₃)}
  {hT₁ : ∀ n, ∀ ω ∈ T₁ n, d R L' N₁ n ω ∈ T₁ (n + 1)}
  {hT₂ : ∀ n, ∀ ω ∈ T₂ n, d R L' N₂ n ω ∈ T₂ (n + 1)}
  {hT₃ : ∀ n, ∀ ω ∈ T₃ n, d R L' N₃ n ω ∈ T₃ (n + 1)}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  (hS : ∀ {p q n : ℕ} (h : p + q = n) {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂},
    φ ∈ S₁ p → ψ ∈ S₂ q → (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ S₃ n)
  (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆)
  (ν : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
  (hT : ∀ {p q n : ℕ} (h : p + q = n) {φ : L' [⋀^Fin p]→ₗ[R] N₁} {ψ : L' [⋀^Fin q]→ₗ[R] N₂},
    φ ∈ T₁ p → ψ ∈ T₂ q → (pairedWedge ν φ ψ).domDomCongr (finCongr h) ∈ T₃ n)
  (hν : ∀ (x : L') m n, ⁅x, ν m n⁆ = ν ⁅x, m⁆ n + ν m ⁅x, n⁆)
  {e₁ : M₁ →ₗ[R] N₁} {e₂ : M₂ →ₗ[R] N₂} {e₃ : M₃ →ₗ[R] N₃} {φ : L' →ₗ⁅R⁆ L}
  {F₁ : cochainSubcomplex S₁ hS₁ ⟶ cochainSubcomplex T₁ hT₁}
  {F₂ : cochainSubcomplex S₂ hS₂ ⟶ cochainSubcomplex T₂ hT₂}
  {F₃ : cochainSubcomplex S₃ hS₃ ⟶ cochainSubcomplex T₃ hT₃}

/-- **Naturality of the cup product.** Cochain maps `F₁`, `F₂`, `F₃` of subcomplexes that pull back
along a Lie algebra morphism `φ` and push forward along coefficient maps `e₁`, `e₂`, `e₃` carrying
the pairing `μ` to the pairing `ν` send the cup product along `μ` to the cup product along `ν` on
cohomology. -/
theorem homologyMap_cochainSubcomplexCup
    (hF₁ : ∀ n (ω : S₁ n), Subtype.val (α := L' [⋀^Fin n]→ₗ[R] N₁) ((F₁.f n).hom ω) =
      cochainMap e₁ φ n ω)
    (hF₂ : ∀ n (ω : S₂ n), Subtype.val (α := L' [⋀^Fin n]→ₗ[R] N₂) ((F₂.f n).hom ω) =
      cochainMap e₂ φ n ω)
    (hF₃ : ∀ n (ω : S₃ n), Subtype.val (α := L' [⋀^Fin n]→ₗ[R] N₃) ((F₃.f n).hom ω) =
      cochainMap e₃ φ n ω)
    (he : ∀ m n, ν (e₁ m) (e₂ n) = e₃ (μ m n)) {p q n : ℕ} (h : p + q = n)
    (α : (cochainSubcomplex S₁ hS₁).homology p) (β : (cochainSubcomplex S₂ hS₂).homology q) :
    (homologyMap F₃ n).hom (cochainSubcomplexCup μ hS hμ p q n h α β) =
      cochainSubcomplexCup ν hT hν p q n h ((homologyMap F₁ p).hom α) ((homologyMap F₂ q).hom β) :=
  CochainComplex.homologyMap_moduleCatHomologyMap₂ (K₁ := cochainSubcomplex S₁ hS₁)
    (K₂ := cochainSubcomplex S₂ hS₂) (K₀ := cochainSubcomplex S₃ hS₃)
    (cochainSubcomplexCupCochain μ hS) (d_cochainSubcomplexCupCochain μ hS hμ)
    (L₁ := cochainSubcomplex T₁ hT₁) (L₂ := cochainSubcomplex T₂ hT₂)
    (L₀ := cochainSubcomplex T₃ hT₃) (cochainSubcomplexCupCochain ν hT)
    (d_cochainSubcomplexCupCochain ν hT hν) F₁ F₂ F₃
    -- The carriers of the subcomplexes are `(cochainSubcomplex S hS).X n` rather than `S n`, so
    -- the computation on underlying cochains is assembled as a term instead of by rewriting.
    (fun p q n h a b ↦ Subtype.ext <| (hF₃ n _).trans <|
      (cochainMap_domDomCongr e₃ φ (finCongr h) _).trans <| congrArg (domDomCongr (finCongr h)) <|
        (cochainMap_pairedWedge μ ν e₁ e₂ e₃ φ he (Subtype.val (α := L [⋀^Fin p]→ₗ[R] M₁) a)
          (Subtype.val (α := L [⋀^Fin q]→ₗ[R] M₂) b)).trans <|
          congrArg₂ (fun x y ↦ pairedWedge ν x y) (hF₁ p a).symm (hF₂ q b).symm)
    p q n h α β

end Naturality


/-! ### The cup product on relative cohomology -/

section Relative

variable [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] {H : LieSubalgebra R L} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The paired wedge of relative cochains is relative**, for a pairing on which `H` acts by
derivations: it vanishes when an argument lies in `H`, and it is annihilated by the Lie
derivatives along `H`. -/
theorem pairedWedge_mem_relativeCochains
    (hμ : ∀ y ∈ H, ∀ m n, ⁅y, μ m n⁆ = μ ⁅y, m⁆ n + μ m ⁅y, n⁆) {p q : ℕ}
    {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂} (hφ : φ ∈ relativeCochains R M₁ H p)
    (hψ : ψ ∈ relativeCochains R M₂ H q) :
    pairedWedge μ φ ψ ∈ relativeCochains R M₃ H (p + q) := by
  obtain ⟨hφH, hφL⟩ := mem_relativeCochains_iff.mp hφ
  obtain ⟨hψH, hψL⟩ := mem_relativeCochains_iff.mp hψ
  refine mem_relativeCochains_iff.mpr ⟨Submodule.mem_conormalForms.mp <|
    Submodule.pairedWedge_mem_conormalForms μ (Submodule.mem_conormalForms.mpr hφH)
      (Submodule.mem_conormalForms.mpr hψH), fun y hy ↦ ?_⟩
  simp [lie_pairedWedge μ y (hμ y hy), hφL y hy, hψL y hy]

/-- The paired wedge of relative cochains, reindexed along `p + q = n`, is relative: the closure
hypothesis under which `cochainSubcomplexCup` gives the cup product on relative cohomology. -/
theorem domDomCongr_pairedWedge_mem_relativeCochains
    (hμ : ∀ y ∈ H, ∀ m n, ⁅y, μ m n⁆ = μ ⁅y, m⁆ n + μ m ⁅y, n⁆) {p q n : ℕ} (h : p + q = n)
    {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂} (hφ : φ ∈ relativeCochains R M₁ H p)
    (hψ : ψ ∈ relativeCochains R M₂ H q) :
    (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈ relativeCochains R M₃ H n :=
  domDomCongr_mem_relativeCochains (pairedWedge_mem_relativeCochains μ hμ hφ hψ) (finCongr h)

variable (H) (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆)

/-- **The cup product on relative Lie algebra cohomology**
`H^p(L, H; M₁) × H^q(L, H; M₂) → H^n(L, H; M₃)`, `p + q = n`, along a pairing `μ` on which `L`
acts by derivations: the class of the paired wedge of representing relative cocycles. -/
noncomputable abbrev relativeCup (p q n : ℕ) (h : p + q = n) :
    relativeCohomology R M₁ H p →ₗ[R] relativeCohomology R M₂ H q →ₗ[R]
      relativeCohomology R M₃ H n :=
  cochainSubcomplexCup μ (domDomCongr_pairedWedge_mem_relativeCochains μ fun y _ ↦ hμ y) hμ p q n h

variable {N₁ N₂ N₃ : Type w} [AddCommGroup N₁] [Module R N₁] [LieRingModule L' N₁]
  [LieModule R L' N₁] [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
  [AddCommGroup N₃] [Module R N₃] [LieRingModule L' N₃] [LieModule R L' N₃]
  {H' : LieSubalgebra R L'} (ν : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
  (hν : ∀ (x : L') m n, ⁅x, ν m n⁆ = ν ⁅x, m⁆ n + ν m ⁅x, n⁆)
  {e₁ : M₁ →ₗ[R] N₁} {e₂ : M₂ →ₗ[R] N₂} {e₃ : M₃ →ₗ[R] N₃} {φ : L' →ₗ⁅R⁆ L}

/-- **Naturality of the relative cup product**: the maps on relative cohomology induced by a map of
pairs and coefficient maps carrying the pairing `μ` to the pairing `ν` respect the cup products. -/
theorem relativeCohomologyMap_relativeCup (he₁ : ∀ (x : L') (m : M₁), e₁ ⁅φ x, m⁆ = ⁅x, e₁ m⁆)
    (he₂ : ∀ (x : L') (m : M₂), e₂ ⁅φ x, m⁆ = ⁅x, e₂ m⁆)
    (he₃ : ∀ (x : L') (m : M₃), e₃ ⁅φ x, m⁆ = ⁅x, e₃ m⁆) (hφ : ∀ x ∈ H', φ x ∈ H)
    (he : ∀ m n, ν (e₁ m) (e₂ n) = e₃ (μ m n)) {p q n : ℕ} (h : p + q = n)
    (α : relativeCohomology R M₁ H p) (β : relativeCohomology R M₂ H q) :
    (relativeCohomologyMap e₃ φ he₃ hφ n).hom (relativeCup H μ hμ p q n h α β) =
      relativeCup H' ν hν p q n h ((relativeCohomologyMap e₁ φ he₁ hφ p).hom α)
        ((relativeCohomologyMap e₂ φ he₂ hφ q).hom β) := by
  simp only [relativeCohomologyMap_def]
  -- The closure hypotheses are proofs, so unification cannot recover them from the goal.
  exact homologyMap_cochainSubcomplexCup
    μ (domDomCongr_pairedWedge_mem_relativeCochains μ fun y _ ↦ hμ y) hμ
    ν (domDomCongr_pairedWedge_mem_relativeCochains ν fun y _ ↦ hν y) hν
    (coe_relativeCochainComplexMap_f_apply he₁ hφ) (coe_relativeCochainComplexMap_f_apply he₂ hφ)
    (coe_relativeCochainComplexMap_f_apply he₃ hφ) he h α β

end Relative

/-! ### The cup product on the cohomology of a pair `(𝔤, K)` -/

section Equivariant

variable [LieRingModule L M₁] [LieModule R L M₁] [LieRingModule L M₂] [LieModule R L M₂]
  [LieRingModule L M₃] [LieModule R L M₃] {K : Type*} {Ad : K → L →ₗ⁅R⁆ L}
  {ρ₁ : K → M₁ →ₗ[R] M₁} {ρ₂ : K → M₂ →ₗ[R] M₂} {ρ₃ : K → M₃ →ₗ[R] M₃} {H : LieSubalgebra R L}
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The paired wedge of `K`-equivariant relative cochains is `K`-equivariant and relative**, for
a pairing on which `H` acts by derivations and which intertwines the actions of `K`. -/
theorem pairedWedge_mem_equivariantRelativeCochains
    (hμ : ∀ y ∈ H, ∀ m n, ⁅y, μ m n⁆ = μ ⁅y, m⁆ n + μ m ⁅y, n⁆)
    (hμK : ∀ k m n, μ (ρ₁ k m) (ρ₂ k n) = ρ₃ k (μ m n)) {p q : ℕ}
    {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂}
    (hφ : φ ∈ equivariantRelativeCochains R M₁ Ad ρ₁ H p)
    (hψ : ψ ∈ equivariantRelativeCochains R M₂ Ad ρ₂ H q) :
    pairedWedge μ φ ψ ∈ equivariantRelativeCochains R M₃ Ad ρ₃ H (p + q) := by
  refine mem_equivariantRelativeCochains_iff.mpr ⟨pairedWedge_mem_relativeCochains μ hμ
    (mem_equivariantRelativeCochains_iff.mp hφ).1 (mem_equivariantRelativeCochains_iff.mp hψ).1,
    fun k v ↦ ?_⟩
  have hφk : φ.compLinearMap (Ad k : L →ₗ[R] L) = (ρ₁ k).compAlternatingMap φ := by
    ext w
    exact (mem_equivariantRelativeCochains_iff.mp hφ).2 k w
  have hψk : ψ.compLinearMap (Ad k : L →ₗ[R] L) = (ρ₂ k).compAlternatingMap ψ := by
    ext w
    exact (mem_equivariantRelativeCochains_iff.mp hψ).2 k w
  have hμk : μ.compl₁₂ (ρ₁ k) (ρ₂ k) = μ.compr₂ (ρ₃ k) := LinearMap.ext₂ (hμK k)
  have key : (pairedWedge μ φ ψ).compLinearMap (Ad k : L →ₗ[R] L) =
      (ρ₃ k).compAlternatingMap (pairedWedge μ φ ψ) := by
    rw [pairedWedge_compLinearMap, hφk, hψk, pairedWedge_compAlternatingMap, hμk,
      LinearMap.compAlternatingMap_pairedWedge]
  exact congr($key v)

/-- The paired wedge of `K`-equivariant relative cochains, reindexed along `p + q = n`, is
`K`-equivariant and relative: the closure hypothesis under which `cochainSubcomplexCup` gives the
cup product on the cohomology of the equivariant relative complexes. -/
theorem domDomCongr_pairedWedge_mem_equivariantRelativeCochains
    (hμ : ∀ y ∈ H, ∀ m n, ⁅y, μ m n⁆ = μ ⁅y, m⁆ n + μ m ⁅y, n⁆)
    (hμK : ∀ k m n, μ (ρ₁ k m) (ρ₂ k n) = ρ₃ k (μ m n)) {p q n : ℕ} (h : p + q = n)
    {φ : L [⋀^Fin p]→ₗ[R] M₁} {ψ : L [⋀^Fin q]→ₗ[R] M₂}
    (hφ : φ ∈ equivariantRelativeCochains R M₁ Ad ρ₁ H p)
    (hψ : ψ ∈ equivariantRelativeCochains R M₂ Ad ρ₂ H q) :
    (pairedWedge μ φ ψ).domDomCongr (finCongr h) ∈
      equivariantRelativeCochains R M₃ Ad ρ₃ H n :=
  domDomCongr_mem_equivariantRelativeCochains
    (pairedWedge_mem_equivariantRelativeCochains μ hμ hμK hφ hψ) (finCongr h)

variable (Ad ρ₁ ρ₂ ρ₃ H) (hρ₁ : ∀ k x m, ρ₁ k ⁅x, m⁆ = ⁅Ad k x, ρ₁ k m⁆)
  (hρ₂ : ∀ k x m, ρ₂ k ⁅x, m⁆ = ⁅Ad k x, ρ₂ k m⁆) (hρ₃ : ∀ k x m, ρ₃ k ⁅x, m⁆ = ⁅Ad k x, ρ₃ k m⁆)
  (hμ : ∀ (x : L) m n, ⁅x, μ m n⁆ = μ ⁅x, m⁆ n + μ m ⁅x, n⁆)
  (hμK : ∀ k m n, μ (ρ₁ k m) (ρ₂ k n) = ρ₃ k (μ m n))

/-- **The cup product on the cohomology of the `K`-equivariant relative complexes**, for a pairing
`μ` on which `L` acts by derivations and which intertwines the actions of `K`. When `K` is a Lie
group with Lie algebra `H` acting on `(L, K)`-modules, this is the cup product on the relative Lie
algebra cohomology `H^•(L, K; -)` of the pair `(L, K)`. -/
noncomputable abbrev equivariantRelativeCup (p q n : ℕ) (h : p + q = n) :
    equivariantRelativeCohomology R M₁ Ad ρ₁ H hρ₁ p →ₗ[R]
      equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ q →ₗ[R]
        equivariantRelativeCohomology R M₃ Ad ρ₃ H hρ₃ n :=
  cochainSubcomplexCup μ
    (domDomCongr_pairedWedge_mem_equivariantRelativeCochains μ (fun y _ ↦ hμ y) hμK) hμ p q n h

variable {N₁ N₂ N₃ : Type w} [AddCommGroup N₁] [Module R N₁] [LieRingModule L' N₁]
  [LieModule R L' N₁] [AddCommGroup N₂] [Module R N₂] [LieRingModule L' N₂] [LieModule R L' N₂]
  [AddCommGroup N₃] [Module R N₃] [LieRingModule L' N₃] [LieModule R L' N₃]
  {K' : Type*} {Ad' : K' → L' →ₗ⁅R⁆ L'} {σ₁ : K' → N₁ →ₗ[R] N₁} {σ₂ : K' → N₂ →ₗ[R] N₂}
  {σ₃ : K' → N₃ →ₗ[R] N₃} {H' : LieSubalgebra R L'}
  {hσ₁ : ∀ k x m, σ₁ k ⁅x, m⁆ = ⁅Ad' k x, σ₁ k m⁆} {hσ₂ : ∀ k x m, σ₂ k ⁅x, m⁆ = ⁅Ad' k x, σ₂ k m⁆}
  {hσ₃ : ∀ k x m, σ₃ k ⁅x, m⁆ = ⁅Ad' k x, σ₃ k m⁆}
  (ν : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (hν : ∀ (x : L') m n, ⁅x, ν m n⁆ = ν ⁅x, m⁆ n + ν m ⁅x, n⁆)
  (hνK : ∀ k m n, ν (σ₁ k m) (σ₂ k n) = σ₃ k (ν m n))
  {e₁ : M₁ →ₗ[R] N₁} {e₂ : M₂ →ₗ[R] N₂} {e₃ : M₃ →ₗ[R] N₃} {φ : L' →ₗ⁅R⁆ L} {f : K' → K}

/-- **Naturality of the equivariant relative cup product**: the maps on cohomology induced by a
map of pairs intertwining the actions along `f : K' → K`, and coefficient maps carrying the
pairing `μ` to the pairing `ν`, respect the cup products. -/
theorem equivariantRelativeCohomologyMap_equivariantRelativeCup
    (he₁ : ∀ (x : L') (m : M₁), e₁ ⁅φ x, m⁆ = ⁅x, e₁ m⁆)
    (he₂ : ∀ (x : L') (m : M₂), e₂ ⁅φ x, m⁆ = ⁅x, e₂ m⁆)
    (he₃ : ∀ (x : L') (m : M₃), e₃ ⁅φ x, m⁆ = ⁅x, e₃ m⁆) (hφ : ∀ x ∈ H', φ x ∈ H)
    (hAd : ∀ k x, φ (Ad' k x) = Ad (f k) (φ x))
    (hCoeff₁ : ∀ k m, e₁ (ρ₁ (f k) m) = σ₁ k (e₁ m))
    (hCoeff₂ : ∀ k m, e₂ (ρ₂ (f k) m) = σ₂ k (e₂ m))
    (hCoeff₃ : ∀ k m, e₃ (ρ₃ (f k) m) = σ₃ k (e₃ m))
    (he : ∀ m n, ν (e₁ m) (e₂ n) = e₃ (μ m n)) {p q n : ℕ} (h : p + q = n)
    (α : equivariantRelativeCohomology R M₁ Ad ρ₁ H hρ₁ p)
    (β : equivariantRelativeCohomology R M₂ Ad ρ₂ H hρ₂ q) :
    (equivariantRelativeCohomologyMap (hρ' := hσ₃) e₃ φ f he₃ hφ hAd hCoeff₃ n).hom
        (equivariantRelativeCup Ad ρ₁ ρ₂ ρ₃ H μ hρ₁ hρ₂ hρ₃ hμ hμK p q n h α β) =
      equivariantRelativeCup Ad' σ₁ σ₂ σ₃ H' ν hσ₁ hσ₂ hσ₃ hν hνK p q n h
        ((equivariantRelativeCohomologyMap (hρ' := hσ₁) e₁ φ f he₁ hφ hAd hCoeff₁ p).hom α)
        ((equivariantRelativeCohomologyMap (hρ' := hσ₂) e₂ φ f he₂ hφ hAd hCoeff₂ q).hom β) := by
  simp only [equivariantRelativeCohomologyMap_def]
  -- The closure hypotheses are proofs, so unification cannot recover them from the goal.
  exact homologyMap_cochainSubcomplexCup
    μ (domDomCongr_pairedWedge_mem_equivariantRelativeCochains μ (fun y _ ↦ hμ y) hμK) hμ
    ν (domDomCongr_pairedWedge_mem_equivariantRelativeCochains ν (fun y _ ↦ hν y) hνK) hν
    (coe_equivariantRelativeCochainComplexMap_f_apply he₁ hφ hAd hCoeff₁)
    (coe_equivariantRelativeCochainComplexMap_f_apply he₂ hφ hAd hCoeff₂)
    (coe_equivariantRelativeCochainComplexMap_f_apply he₃ hφ hAd hCoeff₃) he h α β

end Equivariant

end TauCeti.LieModule.Cohomology
