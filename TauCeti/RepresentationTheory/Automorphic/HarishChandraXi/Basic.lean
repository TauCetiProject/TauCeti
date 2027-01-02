/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.EquivariantExtension
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Group.Subgroup.CompactClosure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Subgroup.LocallyCompact

/-!
# Harish-Chandra's `Ξ` function

Let `G` be a topological group, `P` a locally compact subgroup and `K` a compact subgroup. Write
`δ_P` for the modular character `MeasureTheory.Measure.modularCharacter` of `P`. It is trivial on
`P ∩ K`, so `ρ(p k) := δ_P(p)` is well defined on `P K` (`Subgroup.harishChandraRho`, extended by
`0`). **Harish-Chandra's function** (`Subgroup.harishChandraXi`) is

`Ξ(g) = ∫_K ρ(k g)^{1/2} dk`,

where `dk` is the Haar probability measure `TauCeti.haarProb ↥K`. The case of interest is the
Iwasawa decomposition `G = P K`, for `P` a minimal parabolic subgroup of a reductive group over a
local field and `K` a suitable maximal compact subgroup. Only `G = P K` is used here.

The realization of `Ξ`, for unimodular `G`, and of `δ_G^{-1/2} Ξ` in general as a matrix coefficient
of the unitary normalized induction of the trivial character of `P` is in
`TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.UnitaryInduction`.

## Main definitions

* `Subgroup.harishChandraRho P K`: the function `p k ↦ δ_P(p)` on `P K`, extended by `0` to `G`.
* `Subgroup.harishChandraXi P K`: Harish-Chandra's function `Ξ(g) = ∫_K ρ(k g)^{1/2} dk`.

## Main results

For `K` with compact closure:

* `Subgroup.harishChandraRho_mul`: `ρ(p k) = δ_P(p)` for `p ∈ P` and `k ∈ K`.
* `Subgroup.continuousOn_harishChandraRho`: `ρ` is continuous on `P K`.
* `Subgroup.exists_harishChandraRho_le_mul`: if `K ⊆ P K'`, where `K'` also has compact closure,
  then `ρ_K` is bounded by a multiple of `ρ_{K'}`.

For `G = P K`:

* `Subgroup.continuous_harishChandraRho`, `Subgroup.continuous_harishChandraXi`,
  `Subgroup.harishChandraXi_pos`: `ρ` and `Ξ` are continuous, and `Ξ` is positive.
* `Subgroup.integral_harishChandraXi_mul_mul`: the **doubling identity**
  `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)`.
* `Subgroup.isSphericalFunction_harishChandraXi`: `Ξ` is a spherical function for `(G, K)`.
* `Subgroup.harishChandraXi_eq_one_of_modularCharacter_eq_one`: `Ξ = 1` if `P` is unimodular.
* `Subgroup.exists_harishChandraXi_mul_le`: `Ξ(g s) ≤ C Ξ(g)` for `s` in a compact set.

For `G = P K` Hausdorff and second countable:

* `Subgroup.harishChandraXi_eq_modularCharacter_mul_inv`: `Ξ(g) = δ_G(g) Ξ(g⁻¹)`, and
  `Subgroup.harishChandraXi_le_sqrt_modularCharacter`: `Ξ(g) ≤ δ_G(g)^{1/2}`. If `G` is unimodular,
  then `Ξ(g⁻¹) = Ξ(g)` (`Subgroup.harishChandraXi_inv`) and `Ξ(g) ≤ 1`
  (`Subgroup.harishChandraXi_le_one`).
* `Subgroup.exists_harishChandraXi_mul_mul_le`: `Ξ(s₁ g s₂) ≤ C Ξ(g)` for `s₁` and `s₂` in compact
  sets.
* `Subgroup.exists_mul_le_harishChandraXi_and_le_mul`: if also `G = P K'`, the functions `Ξ` of `K`
  and of `K'` are bounded by positive multiples of each other.

## References

* [BP15] R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3, §1.5: the definition of `Ξ`, pp. 29–30, and
  the doubling identity, Proposition 1.5.1(vi), p. 31.

## Provenance

Adapted from `https://github.com/SamPease/GSpinGGP` at commit
`3884ddffda17bf87d3708fc891e2c5d16799639c` (Apache 2.0, Copyright 2026 Samantha Pease):
`GSpinGGP/HarmonicAnalysis/HarishChandraXi.lean` (`IwasawaDecomp.rho`, `IwasawaDecomp.xi`, and
their elementary and unimodular properties).
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped NNReal Pointwise

namespace Subgroup

/-! ### The function `ρ(p k) = δ_P(p)` -/

section Rho

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The modular character `δ_P`, as a one-dimensional real representation of `P`. -/
private def modularRepresentation (P : Subgroup G) [LocallyCompactSpace ↥P] :
    Representation ℝ ↥P ℝ :=
  .ofLinearCharacter (NNReal.toRealHom.toMonoidHom.comp modularCharacter).toHomUnits

private theorem modularRepresentation_apply (P : Subgroup G) [LocallyCompactSpace ↥P] (p : ↥P)
    (x : ℝ) : modularRepresentation P p x = (modularCharacter p : ℝ) * x := by
  simp [modularRepresentation]

/-- The function `p k ↦ δ_P(p)` on `P K`, extended by `0` to `G`, where `δ_P` is the modular
character of `P`. If the closure of `K` is compact, the value does not depend on the factorization
(`Subgroup.harishChandraRho_mul`). -/
def harishChandraRho (P K : Subgroup G) [LocallyCompactSpace ↥P] : G → ℝ :=
  (modularRepresentation P).cosetExtension P.subtype (fun _ : Unit ↦ 1) K fun _ ↦ 1

variable (P K : Subgroup G) [LocallyCompactSpace ↥P]

/-- The definition of `ρ` as the extension by `0` of the function `p K ↦ δ_P(p)` on the image of `P`
in `G ⧸ K`, with `δ_P` as a one-dimensional real representation of `P`. It holds for every `K`; if
the closure of `K` is not compact, a coset can contain elements of `P` with different `δ_P`, and
`Representation.cosetExtension_def` says which value is taken. -/
theorem harishChandraRho_def (g : G) :
    P.harishChandraRho K g =
      (Representation.ofLinearCharacter
        (NNReal.toRealHom.toMonoidHom.comp (modularCharacter (G := ↥P))).toHomUnits).cosetExtension
          P.subtype (fun _ : Unit ↦ 1) K (fun _ ↦ 1) g := by
  rw [harishChandraRho, modularRepresentation]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace ↥P] in
private theorem mk_mul_one_eq_mk_iff {p : ↥P} {g : G} :
    ((P.subtype p * 1 : G) : G ⧸ K) = g ↔ (p : G)⁻¹ * g ∈ K := by
  rw [mul_one, QuotientGroup.eq, coe_subtype]

/-- `ρ(g) = 0` outside `P K`. -/
theorem harishChandraRho_of_notMem {g : G} (hg : g ∉ (P : Set G) * (K : Set G)) :
    P.harishChandraRho K g = 0 :=
  Representation.cosetExtension_eq_zero_of_not_exists _ _ _ _ _ fun ⟨p, _, h⟩ ↦
    hg ⟨p, p.property, _, (P.mk_mul_one_eq_mk_iff K).mp h, mul_inv_cancel_left _ _⟩

/-- `ρ` is right `K`-invariant. -/
@[simp]
theorem harishChandraRho_mul_right (g : G) {k : G} (hk : k ∈ K) :
    P.harishChandraRho K (g * k) = P.harishChandraRho K g :=
  Representation.cosetExtension_mul_right _ _ _ _ _ _ hk

/-- `ρ(g) > 0` for `g ∈ P K`. -/
theorem harishChandraRho_pos {g : G} (hg : g ∈ (P : Set G) * (K : Set G)) :
    0 < P.harishChandraRho K g := by
  classical
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp hg
  have hex : ∃ x : ↥P × Unit, ((P.subtype x.1 * 1 : G) : G ⧸ K) = (p * k : G) :=
    ⟨(⟨p, hp⟩, ()), (P.mk_mul_one_eq_mk_iff K).mpr (by simpa using hk)⟩
  rw [harishChandraRho, Representation.cosetExtension_def, Function.extend_def, dite_eq_left hex,
    modularRepresentation_apply, mul_one]
  exact_mod_cast modularCharacterFun_pos _

/-- `ρ` is nonnegative. -/
theorem harishChandraRho_nonneg (g : G) : 0 ≤ P.harishChandraRho K g := by
  by_cases hg : g ∈ (P : Set G) * (K : Set G)
  · exact (P.harishChandraRho_pos K hg).le
  · exact (P.harishChandraRho_of_notMem K hg).ge

-- It suffices that `K` has compact closure. For compact `K` this is found by instance search.
variable [CompactSpace ↥K.topologicalClosure]

private theorem cosetCompatible_modularRepresentation :
    (modularRepresentation P).CosetCompatible P.subtype (fun _ : Unit ↦ 1) K fun _ ↦ 1 :=
  (Representation.cosetCompatible_iff _ _ _ _ _).mpr fun p _ _ hp ↦ by
    have h := modularCharacter_eq_one_of_coe_mem_topologicalClosure (a := p)
      (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K.topologicalClosure›)
      (K.le_topologicalClosure (by simpa using hp))
    rw [modularRepresentation_apply, h, NNReal.coe_one, one_mul]

/-- `ρ(p g) = δ_P(p) ρ(g)` for `p ∈ P`. -/
@[simp]
theorem harishChandraRho_mul_left (p : ↥P) (g : G) :
    P.harishChandraRho K ((p : G) * g) = (modularCharacter p : ℝ) * P.harishChandraRho K g :=
  (Representation.cosetExtension_mul_left _ _ _ _ _ (P.cosetCompatible_modularRepresentation K)
    p g).trans (modularRepresentation_apply P p _)

/-- `ρ(1) = 1`. -/
theorem harishChandraRho_one : P.harishChandraRho K 1 = 1 :=
  Representation.cosetExtension_apply_map _ _ _ _ _ (P.cosetCompatible_modularRepresentation K) ()

/-- `ρ(p k) = δ_P(p)` for `p ∈ P` and `k ∈ K`. -/
theorem harishChandraRho_mul (p : ↥P) {k : G} (hk : k ∈ K) :
    P.harishChandraRho K ((p : G) * k) = (modularCharacter p : ℝ) := by
  rw [P.harishChandraRho_mul_right K _ hk, ← mul_one (p : G), P.harishChandraRho_mul_left K,
    P.harishChandraRho_one K, mul_one]

/-- `ρ(p) = δ_P(p)` for `p ∈ P`. -/
@[simp]
theorem harishChandraRho_coe (p : ↥P) : P.harishChandraRho K p = (modularCharacter p : ℝ) := by
  simpa using P.harishChandraRho_mul K p K.one_mem

/-- `ρ(k) = 1` for `k ∈ K`. -/
@[simp]
theorem harishChandraRho_eq_one_of_mem {k : G} (hk : k ∈ K) : P.harishChandraRho K k = 1 := by
  simpa using P.harishChandraRho_mul K 1 hk

/-- The **cocycle relation**: if `x = p k` with `p ∈ P` and `k ∈ K`, then
`ρ(x y) = ρ(x) ρ(k y)`. -/
theorem harishChandraRho_mul_eq_mul {x : G} {p : ↥P} {k : ↥K} (hx : (p : G) * k = x) (y : G) :
    P.harishChandraRho K (x * y) = P.harishChandraRho K x * P.harishChandraRho K ((k : G) * y) := by
  rw [← hx, mul_assoc, P.harishChandraRho_mul_left K p, P.harishChandraRho_mul K p k.property]

/-- `ρ` is continuous on `P K`. -/
theorem continuousOn_harishChandraRho :
    ContinuousOn (P.harishChandraRho K) ((P : Set G) * (K : Set G)) := by
  have hex (g : ↥((P : Set G) * (K : Set G))) : ∃ (p : ↥P) (k : ↥K), (p : G) * k = g := by
    obtain ⟨p, hp, k, hk, h⟩ := Set.mem_mul.mp g.property
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, h⟩
  choose p k hpk using hex
  have hρ (g : ↥((P : Set G) * (K : Set G))) :
      P.harishChandraRho K g = (modularCharacter (p g) : ℝ) := by
    conv_lhs => rw [← hpk g, P.harishChandraRho_mul K (p g) (k g).property]
  refine continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_iff_ultrafilter.mpr fun g u hu ↦ ?_
  -- Along an ultrafilter converging to `g`, the component in `K` converges to some `l` in the
  -- closure of `K`, so the component in `P` converges in `G` to `g * l⁻¹` and hence in `P`, to `q`
  -- say.
  obtain ⟨l, hl⟩ : ∃ l : ↥K.topologicalClosure,
      Tendsto (fun x ↦ inclusion K.le_topologicalClosure (k x)) u (𝓝 l) :=
    ⟨_, (u.map fun x ↦ inclusion K.le_topologicalClosure (k x)).le_nhds_lim⟩
  have hp : Tendsto (fun x ↦ (p x : G)) u (𝓝 ((g : G) * (l : G)⁻¹)) :=
    (Tendsto.mul ((continuous_subtypeVal.tendsto g).comp hu)
      ((continuous_subtypeVal.tendsto l).comp hl).inv).congr fun x ↦
      (eq_mul_inv_of_mul_eq (hpk x)).symm
  obtain ⟨q, hq⟩ := P.exists_tendsto_of_tendsto_coe hp
  -- The limits `q` and `g * l⁻¹` are inseparable, so `q⁻¹ * p g` lies in the closure of `K`.
  have hins : Inseparable (q : G) ((g : G) * (l : G)⁻¹) :=
    tendsto_nhds_unique_inseparable ((continuous_subtypeVal.tendsto q).comp hq) hp
  have hmem : (q : G)⁻¹ * p g ∈ K.topologicalClosure := by
    have h := (hins.inv.mul (.refl (p g : G))).mem_closed_iff
      K.isClosed_topologicalClosure
    refine h.mpr ?_
    rw [eq_mul_inv_of_mul_eq (hpk g)]
    simpa [mul_assoc, -topologicalClosure_coe] using K.topologicalClosure.mul_mem l.property
      (K.le_topologicalClosure (K.inv_mem (k g).property))
  rw [Set.domRestrict_apply, hρ g, modularCharacter_eq_of_inv_mul_mem_topologicalClosure
    (isCompact_iff_compactSpace.mpr ‹CompactSpace ↥K.topologicalClosure›) hmem]
  exact (((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).tendsto q).comp
    hq).congr fun x ↦ (hρ x).symm

/-- If `G = P K`, then `ρ` is continuous. -/
@[fun_prop]
theorem continuous_harishChandraRho (hPK : (P : Set G) * (K : Set G) = univ) :
    Continuous (P.harishChandraRho K) :=
  continuousOn_univ.mp (hPK ▸ P.continuousOn_harishChandraRho K)

/-- If `K ⊆ P K'`, then `ρ_K ≤ C ρ_{K'}` for a positive constant `C`. -/
theorem exists_harishChandraRho_le_mul (K' : Subgroup G) [CompactSpace ↥K'.topologicalClosure]
    (hK' : (K : Set G) ⊆ (P : Set G) * (K' : Set G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, P.harishChandraRho K g ≤ C * P.harishChandraRho K' g := by
  have hKc : IsCompact (K.topologicalClosure : Set G) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have hKc' : IsCompact (K'.topologicalClosure : Set G) :=
    isCompact_iff_compactSpace.mpr inferInstance
  -- If `k = p k'` with `k ∈ K` and `k' ∈ K'`, then `p` lies in a compact subset `T` of `P`.
  let T : Set ↥P :=
    (↑) ⁻¹' _root_.closure ((K.topologicalClosure : Set G) * (K'.topologicalClosure : Set G))
  have hT : IsCompact T := P.isCompact_preimage_coe (hKc.mul hKc').closure isClosed_closure
  have hmemT {p : ↥P} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K') (h : (p : G) * k' = k) : p ∈ T :=
    _root_.subset_closure ⟨k, K.le_topologicalClosure hk, k'⁻¹,
      K'.le_topologicalClosure (K'.inv_mem hk'), (eq_mul_inv_of_mul_eq h).symm⟩
  obtain ⟨q, -, hmin⟩ := hT.exists_isMinOn
    ⟨1, hmemT K.one_mem K'.one_mem (by rw [coe_one, mul_one])⟩
    TauCeti.continuous_modularCharacter.continuousOn
  have hq : 0 < (modularCharacter q : ℝ) := modularCharacterFun_pos q
  refine ⟨(modularCharacter q : ℝ)⁻¹, inv_pos.mpr hq, fun g ↦ ?_⟩
  by_cases hg : g ∈ (P : Set G) * (K : Set G)
  · obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨p', hp', k', hk', h⟩ := Set.mem_mul.mp (hK' hk)
    rw [P.harishChandraRho_mul K ⟨p, hp⟩ hk, P.harishChandraRho_mul_left K' ⟨p, hp⟩, ← h,
      P.harishChandraRho_mul K' ⟨p', hp'⟩ hk', mul_left_comm]
    refine le_mul_of_one_le_right (NNReal.coe_nonneg _) ?_
    rw [inv_mul_eq_div, one_le_div hq]
    exact hmin (hmemT (p := ⟨p', hp'⟩) hk hk' h)
  · rw [P.harishChandraRho_of_notMem K hg]
    exact mul_nonneg (inv_nonneg.mpr hq.le) (P.harishChandraRho_nonneg K' g)

end Rho

/-! ### Harish-Chandra's function `Ξ` -/

section Xi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

/-- **Harish-Chandra's function** `Ξ(g) = ∫_K ρ(k g)^{1/2} dk`, where `ρ(p k) = δ_P(p)` is
`Subgroup.harishChandraRho` and `dk` is the Haar probability measure on `K`. -/
def harishChandraXi (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    [BorelSpace ↥K] (g : G) : ℝ :=
  ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂TauCeti.haarProb ↥K

variable (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K] [BorelSpace ↥K]

/-- The definition of `Ξ` as an integral over `K`. -/
theorem harishChandraXi_def (g : G) :
    P.harishChandraXi K g =
      ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂TauCeti.haarProb ↥K := by
  rw [harishChandraXi]

/-- `Ξ` can be computed with any left-invariant probability measure on `K`. -/
theorem harishChandraXi_eq_integral (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (g : G) :
    P.harishChandraXi K g = ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂ν := by
  rw [TauCeti.eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure ↥K ν, harishChandraXi_def]

/-- `Ξ` is nonnegative. -/
theorem harishChandraXi_nonneg (g : G) : 0 ≤ P.harishChandraXi K g :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- `Ξ(1) = 1`. -/
@[simp]
theorem harishChandraXi_one : P.harishChandraXi K 1 = 1 := by
  simp [harishChandraXi_def]

/-- `Ξ` is right `K`-invariant. -/
@[simp]
theorem harishChandraXi_mul_right (g : G) {k : G} (hk : k ∈ K) :
    P.harishChandraXi K (g * k) = P.harishChandraXi K g := by
  simp only [harishChandraXi_def, ← mul_assoc, P.harishChandraRho_mul_right K _ hk]

/-- `Ξ` is left `K`-invariant. -/
@[simp]
theorem harishChandraXi_mul_left {k : G} (hk : k ∈ K) (g : G) :
    P.harishChandraXi K (k * g) = P.harishChandraXi K g := by
  simpa [harishChandraXi_def, mul_assoc] using
    integral_mul_right_eq_self (μ := TauCeti.haarProb ↥K)
      (fun l : ↥K ↦ √(P.harishChandraRho K ((l : G) * g))) ⟨k, hk⟩

/-- `Ξ` is `K`-bi-invariant. -/
theorem biInvariant_harishChandraXi : K.BiInvariant (P.harishChandraXi K) :=
  biInvariant_iff.mpr fun a b g ↦ by
    rw [P.harishChandraXi_mul_right K _ b.property, P.harishChandraXi_mul_left K a.property]

omit [MeasurableSpace G] [BorelSpace ↥K] in
private theorem continuous_sqrt_harishChandraRho_mul (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : Continuous fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) := by
  fun_prop (disch := exact hPK)

/-- If `G = P K`, then `Ξ` is continuous. -/
@[fun_prop]
theorem continuous_harishChandraXi (hPK : (P : Set G) * (K : Set G) = univ) :
    Continuous (P.harishChandraXi K) :=
  TauCeti.continuous_parametric_integral_of_compactSpace (TauCeti.haarProb ↥K)
    (f := fun g (k : ↥K) ↦ √(P.harishChandraRho K ((k : G) * g)))
    (by unfold Function.uncurry; fun_prop (disch := exact hPK))

/-- If `G = P K`, then `Ξ` is positive. -/
theorem harishChandraXi_pos (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    0 < P.harishChandraXi K g :=
  (P.continuous_sqrt_harishChandraRho_mul K hPK g).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 1) (.of_compactSpace _) (fun _ ↦ Real.sqrt_nonneg _)
    (Real.sqrt_pos.mpr (P.harishChandraRho_pos K (hPK ▸ mem_univ _))).ne'

/-- If `G = P K`, then `Ξ` is a spherical function for `(G, K)` and every left-invariant probability
measure on `K`. This is the case `f = ρ^{1/2}` of `Subgroup.isSphericalFunction_integral_mul`. -/
theorem isSphericalFunction_harishChandraXi {𝕜 : Type*} [RCLike 𝕜]
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    K.IsSphericalFunction ν (fun g ↦ (P.harishChandraXi K g : 𝕜)) := by
  simp only [P.harishChandraXi_eq_integral K ν, ← integral_ofReal]
  refine isSphericalFunction_integral_mul hPK ν (f := fun g ↦ ((√(P.harishChandraRho K g) : ℝ) : 𝕜))
    (by fun_prop (disch := exact hPK)) (by simp)
    (fun g k hk ↦ by rw [P.harishChandraRho_mul_right K g hk]) fun p hp g ↦ ?_
  rw [← RCLike.ofReal_mul, ← Real.sqrt_mul (P.harishChandraRho_nonneg K p),
    P.harishChandraRho_mul_left K ⟨p, hp⟩ g, P.harishChandraRho_coe K ⟨p, hp⟩]

/-- The **doubling identity** ([BP15], Proposition 1.5.1(vi)): if `G = P K`, then
`∫_K Ξ(g₁ k g₂) dν(k) = Ξ(g₁) Ξ(g₂)` for every left-invariant probability measure `ν` on `K`. -/
theorem integral_harishChandraXi_mul_mul (hPK : (P : Set G) * (K : Set G) = univ)
    (ν : Measure ↥K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (g₁ g₂ : G) :
    ∫ k : ↥K, P.harishChandraXi K (g₁ * k * g₂) ∂ν =
      P.harishChandraXi K g₁ * P.harishChandraXi K g₂ := by
  simpa using (P.isSphericalFunction_harishChandraXi (𝕜 := ℝ) K hPK ν).integral_eq_mul g₁ g₂

/-- If `G = P K` and `P` is unimodular, then `Ξ = 1`. -/
theorem harishChandraXi_eq_one_of_modularCharacter_eq_one
    (hPK : (P : Set G) * (K : Set G) = univ) (hP : (modularCharacter : ↥P →* ℝ≥0) = 1) (g : G) :
    P.harishChandraXi K g = 1 := by
  have hρ (x : G) : P.harishChandraRho K x = 1 := by
    obtain ⟨p, k, rfl⟩ := exists_mul_eq_of_mul_eq_univ hPK x
    rw [P.harishChandraRho_mul K p k.property, hP, one_apply, NNReal.coe_one]
  simp [harishChandraXi_def, hρ]

omit P [LocallyCompactSpace ↥P] in
/-- If `G` is unimodular (for instance compact), then `Ξ = 1` for `P = G`. -/
theorem harishChandraXi_top_eq_one [LocallyCompactSpace G]
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (g : G) :
    haveI := (topContinuousMulEquiv (G := G)).toHomeomorph.locallyCompactSpace_iff.2 inferInstance
    (⊤ : Subgroup G).harishChandraXi K g = 1 := by
  have := (topContinuousMulEquiv (G := G)).toHomeomorph.locallyCompactSpace_iff.2 inferInstance
  refine harishChandraXi_eq_one_of_modularCharacter_eq_one ⊤ K
    (by rw [coe_top, univ_mul_of_one_mem K.one_mem]) (MonoidHom.ext fun p ↦ ?_) g
  rw [← (topContinuousMulEquiv (G := G)).modularCharacter_apply p, hG, one_apply, one_apply]

/-- If `G = P K` and `P` is commutative, then `Ξ = 1`. -/
theorem harishChandraXi_eq_one_of_isMulCommutative [IsMulCommutative ↥P]
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) : P.harishChandraXi K g = 1 :=
  P.harishChandraXi_eq_one_of_modularCharacter_eq_one K hPK
    (MonoidHom.ext fun _ ↦ TauCeti.modularCharacter_eq_one_of_mem_center
      (mem_center_iff.mpr fun _ ↦ mul_comm' _ _)) g

/-- **Right translates of `Ξ` by a compact set**: if `G = P K` and `S ⊆ G` is compact, there is
`C > 0` such that `Ξ(g s) ≤ C Ξ(g)` for all `g ∈ G` and `s ∈ S`. -/
theorem exists_harishChandraXi_mul_le (hPK : (P : Set G) * (K : Set G) = univ) {S : Set G}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s ∈ S, P.harishChandraXi K (g * s) ≤ C * P.harishChandraXi K g := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨C, hC⟩ := ((hK.prod hS).image_of_continuousOn
    (f := fun x ↦ √(P.harishChandraRho K (x.1 * x.2)))
    (by fun_prop (disch := exact hPK))).bddAbove
  refine ⟨max C 1, by positivity, fun g s hs ↦ ?_⟩
  simp only [harishChandraXi_def, ← integral_const_mul]
  refine integral_mono (P.continuous_sqrt_harishChandraRho_mul K hPK _).integrable_of_compactSpace
    ((P.continuous_sqrt_harishChandraRho_mul K hPK _).integrable_of_compactSpace.const_mul _)
    fun k ↦ ?_
  obtain ⟨p, l, hkg⟩ := exists_mul_eq_of_mul_eq_univ hPK ((k : G) * g)
  rw [← mul_assoc, P.harishChandraRho_mul_eq_mul K hkg,
    Real.sqrt_mul (P.harishChandraRho_nonneg K _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hC ⟨(l, s), ⟨l.property, hs⟩, rfl⟩).trans (le_max_left _ _)) (Real.sqrt_nonneg _)

end Xi

/-! ### Inversion, left translates and change of `K`

These results use the integration formulas for `G = P K` of
`TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup`, which are stated for Hausdorff second countable
groups. -/

section SecondCountable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The function `x ↦ ρ(x y)^{1/2} ρ(x)^{1/2}` transforms under `P` by `δ_P`. -/
private theorem sqrt_harishChandraRho_mul_sqrt_harishChandraRho_mul_left (y : G) (p : ↥P) (x : G) :
    √(P.harishChandraRho K ((p : G) * x * y)) * √(P.harishChandraRho K ((p : G) * x)) =
      (modularCharacter p : ℝ) • (√(P.harishChandraRho K (x * y)) * √(P.harishChandraRho K x)) := by
  have hp : 0 ≤ (modularCharacter p : ℝ) := NNReal.coe_nonneg _
  rw [mul_assoc, P.harishChandraRho_mul_left K, P.harishChandraRho_mul_left K, Real.sqrt_mul hp,
    Real.sqrt_mul hp, mul_mul_mul_comm, Real.mul_self_sqrt hp, smul_eq_mul]

/-- The **inversion formula** `Ξ(g) = δ_G(g) Ξ(g⁻¹)`, for `G = P K`. -/
theorem harishChandraXi_eq_modularCharacter_mul_inv [LocallyCompactSpace G]
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g = (modularCharacter g : ℝ) * P.harishChandraXi K g⁻¹ := by
  have h := P.integral_mul_right_eq_modularCharacter_smul K hPK (TauCeti.haarProb ↥K)
    (φ := fun x ↦ √(P.harishChandraRho K (x * g⁻¹)) * √(P.harishChandraRho K x))
    (by fun_prop (disch := exact hPK))
    (P.sqrt_harishChandraRho_mul_sqrt_harishChandraRho_mul_left K g⁻¹) g
  simpa [harishChandraXi_def] using h

/-- If `G = P K` is unimodular, then `Ξ(g⁻¹) = Ξ(g)`. -/
theorem harishChandraXi_inv [LocallyCompactSpace G] (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g⁻¹ = P.harishChandraXi K g := by
  rw [P.harishChandraXi_eq_modularCharacter_mul_inv K hPK g, hG, one_apply, NNReal.coe_one, one_mul]

/-- If `G = P K`, then `Ξ(g) ≤ δ_G(g)^{1/2}`. -/
theorem harishChandraXi_le_sqrt_modularCharacter [LocallyCompactSpace G]
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g ≤ √(modularCharacter g : ℝ) := by
  have hρ : ∫ k : ↥K, P.harishChandraRho K ((k : G) * g) ∂TauCeti.haarProb ↥K =
      modularCharacter g := by
    rw [P.integral_mul_right_eq_modularCharacter_smul K hPK (TauCeti.haarProb ↥K)
      (P.continuous_harishChandraRho K hPK) (P.harishChandraRho_mul_left K) g]
    simp
  have hint : Integrable (fun k : ↥K ↦ P.harishChandraRho K ((k : G) * g))
      (TauCeti.haarProb ↥K) :=
    Continuous.integrable_of_compactSpace (by fun_prop (disch := exact hPK))
  have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici
    (.of_forall fun k : ↥K ↦ P.harishChandraRho_nonneg K ((k : G) * g)) hint
    (P.continuous_sqrt_harishChandraRho_mul K hPK g).integrable_of_compactSpace
  rwa [← harishChandraXi_def, hρ] at h

/-- If `G = P K` is unimodular, then `Ξ(g) ≤ 1`. -/
theorem harishChandraXi_le_one [LocallyCompactSpace G] (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) : P.harishChandraXi K g ≤ 1 := by
  simpa [hG] using P.harishChandraXi_le_sqrt_modularCharacter K hPK g

/-- **Two-sided translates of `Ξ` by compact sets**: if `G = P K` and `S₁, S₂ ⊆ G` are compact,
there is `C > 0` such that `Ξ(s₁ g s₂) ≤ C Ξ(g)` for all `g ∈ G`, `s₁ ∈ S₁` and `s₂ ∈ S₂`. -/
theorem exists_harishChandraXi_mul_mul_le (hPK : (P : Set G) * (K : Set G) = univ)
    {S₁ S₂ : Set G} (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂,
      P.harishChandraXi K (s₁ * g * s₂) ≤ C * P.harishChandraXi K g := by
  have : LocallyCompactSpace G := P.isClosed_of_weaklyLocallyCompactSpace
    |>.locallyCompactSpace_of_mul_eq_univ (isCompact_iff_compactSpace.mpr inferInstance) hPK
  obtain ⟨C₂, hC₂, h₂⟩ := P.exists_harishChandraXi_mul_le K hPK hS₂
  obtain ⟨C₁, hC₁, h₁⟩ := P.exists_harishChandraXi_mul_le K hPK hS₁.inv
  obtain ⟨M, hM⟩ := (hS₁.image TauCeti.continuous_modularCharacter).bddAbove
  refine ⟨C₂ * ((M + 1) * C₁), by positivity, fun g s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hs : (modularCharacter s₁ : ℝ) ≤ M + 1 :=
    (NNReal.coe_le_coe.mpr (hM ⟨s₁, hs₁, rfl⟩)).trans (by simp)
  have hleft : P.harishChandraXi K (s₁ * g) ≤ (M + 1) * C₁ * P.harishChandraXi K g :=
    calc P.harishChandraXi K (s₁ * g)
        = modularCharacter s₁ * (modularCharacter g * P.harishChandraXi K (g⁻¹ * s₁⁻¹)) := by
          rw [P.harishChandraXi_eq_modularCharacter_mul_inv K hPK (s₁ * g), map_mul,
            NNReal.coe_mul, mul_inv_rev, mul_assoc]
      _ ≤ (M + 1) * (modularCharacter g * (C₁ * P.harishChandraXi K g⁻¹)) := by
          have := P.harishChandraXi_nonneg K (g⁻¹ * s₁⁻¹)
          gcongr
          exact h₁ g⁻¹ s₁⁻¹ (Set.inv_mem_inv.mpr hs₁)
      _ = (M + 1) * C₁ * P.harishChandraXi K g := by
          rw [P.harishChandraXi_eq_modularCharacter_mul_inv K hPK g]
          ring
  calc P.harishChandraXi K (s₁ * g * s₂) ≤ C₂ * P.harishChandraXi K (s₁ * g) := h₂ _ s₂ hs₂
    _ ≤ C₂ * ((M + 1) * C₁ * P.harishChandraXi K g) := by gcongr
    _ = C₂ * ((M + 1) * C₁) * P.harishChandraXi K g := by ring

private theorem exists_harishChandraXi_le_mul (K' : Subgroup G) [CompactSpace ↥K']
    (hPK : (P : Set G) * (K : Set G) = univ) (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  obtain ⟨c, hc, hint⟩ :=
    P.exists_integral_eq_smul_integral_of_modularCharacter_smul (E := ℝ) K K' hPK hPK'
      (TauCeti.haarProb ↥K) (TauCeti.haarProb ↥K')
  obtain ⟨C, hC, hρ⟩ := P.exists_harishChandraRho_le_mul K K' (hPK' ▸ subset_univ _)
  refine ⟨c * C, mul_pos hc hC, fun g ↦ ?_⟩
  have hψ : Continuous fun x ↦ √(P.harishChandraRho K (x * g)) * √(P.harishChandraRho K x) := by
    fun_prop (disch := exact hPK)
  -- On `K'`, both factors are at most `C^{1/2}` times the corresponding factors for `K'`.
  have hle (k : ↥K') : √(P.harishChandraRho K ((k : G) * g)) * √(P.harishChandraRho K k) ≤
      C * √(P.harishChandraRho K' ((k : G) * g)) := by
    have h1 := (Real.sqrt_le_sqrt (hρ (k * g))).trans_eq (Real.sqrt_mul hC.le _)
    have h2 := Real.sqrt_le_sqrt (hρ k)
    rw [P.harishChandraRho_eq_one_of_mem K' k.property, mul_one] at h2
    calc _ ≤ (√C * √(P.harishChandraRho K' ((k : G) * g))) * √C := by gcongr
      _ = _ := by rw [mul_right_comm, Real.mul_self_sqrt hC.le]
  calc P.harishChandraXi K g
      = ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) * √(P.harishChandraRho K k)
          ∂TauCeti.haarProb ↥K := by
        simp [harishChandraXi_def]
    _ = c * ∫ k : ↥K', √(P.harishChandraRho K ((k : G) * g)) * √(P.harishChandraRho K k)
          ∂TauCeti.haarProb ↥K' :=
        hint _ hψ (P.sqrt_harishChandraRho_mul_sqrt_harishChandraRho_mul_left K g)
    _ ≤ c * (C * P.harishChandraXi K' g) := by
        rw [harishChandraXi_def, ← integral_const_mul C]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact integral_mono (μ := TauCeti.haarProb ↥K')
          (hψ.comp continuous_subtypeVal).integrable_of_compactSpace
          ((P.continuous_sqrt_harishChandraRho_mul K' hPK' g).integrable_of_compactSpace.const_mul
            C) hle
    _ = c * C * P.harishChandraXi K' g := (mul_assoc _ _ _).symm

/-- **Independence of `K`**: if `G = P K = P K'` with `K` and `K'` compact, the functions `Ξ` of `K`
and of `K'` are bounded by positive multiples of each other. -/
theorem exists_mul_le_harishChandraXi_and_le_mul (K' : Subgroup G) [CompactSpace ↥K']
    (hPK : (P : Set G) * (K : Set G) = univ) (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : G,
      c * P.harishChandraXi K' g ≤ P.harishChandraXi K g ∧
        P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  obtain ⟨C, hC, h⟩ := P.exists_harishChandraXi_le_mul K K' hPK hPK'
  obtain ⟨C', hC', h'⟩ := P.exists_harishChandraXi_le_mul K' K hPK' hPK
  exact ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun g ↦ ⟨(inv_mul_le_iff₀ hC').mpr (h' g), h g⟩⟩

end SecondCountable

end Subgroup
