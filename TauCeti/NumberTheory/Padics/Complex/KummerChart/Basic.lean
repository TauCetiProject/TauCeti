/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.KummerChart.FixingGroup
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

/-!
# Kummer charts of a group over `Gal(PadicAlgCl p / ℚ_[p])`

Let `Γ` be a group with a homomorphism `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, and let
`ε ∈ 𝓞_ℂ_[p]♭` be a compatible system of primitive `p ^ n`-th roots of unity
(`PreTilt.IsPrimitiveRootSystem`; in particular `ε♯ = 1` and `ε ≠ 1`). A *Kummer chart* of
`(Γ, j)` is a chart `Λ⟦z⟧ ⊆ A_inf`, `Λ = W(𝔽_{p^f})`, with
`E = z ^ e A(z) + p` generating `ker θ`, together with a subgroup `Γ′ ⊆ Γ` of index prime to `p`
such that `j(Γ′)` fixes `Λ` and `θ(z)` and contains every element of `G_p` doing so, `Γ′`
contains every `g` with `j g` near `1`, and for every `l` some `g ∈ Γ′` has `g(z) = [ε] ^ l z`.

For `Γ = G_K` with `K / ℚ_[p]` finite, `j` the inclusion and `Γ′ = Γ`, every chart with residue
degree `f = f(K / ℚ_[p])` and `θ(z)` a uniformizer of `𝒪[K]` is a Kummer chart.

## Main definitions

* `TauCeti.PadicComplexInt.KummerChart`: a Kummer chart of `(Γ, j)` relative to `ε`.
* `TauCeti.PadicComplexInt.KummerChart.differentBound`: `d = 0` if `e = 1`, else `v_p(e) + 1`.
* `TauCeti.PadicComplexInt.KummerChart.IsUnramified`: `E = z + p` and `e = 1`.
* `TauCeti.PadicComplexInt.KummerChart.ofLocalField`: the Kummer chart of `G_K` attached to a
  chart of residue degree `f(K / ℚ_[p])` whose `θ(z)` is a uniformizer of `𝒪[K]`.

## Main results

* `TauCeti.PadicComplexInt.KummerChart.mem_subgroup_iff`: `g ∈ Γ′` exactly when `j g` fixes `Λ`
  and `θ(z)`.
* `TauCeti.PadicComplexInt.KummerChart.differentBound_eq_zero_iff`: `d = 0 ↔ e = 1`.
* `TauCeti.PadicComplexInt.KummerChart.IsUnramified.differentBound_eq_zero`.
* `TauCeti.PadicComplexInt.KummerChart.exists_isUnramified_of_isUnramified`: for `K / ℚ_[p]`
  unramified, `G_K` has an unramified Kummer chart.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic Geometry and Number
  Theory*, Progr. Math. 253, Birkhäuser, 2006. The chart of `G_K` attached to a uniformiser
  (`ofLocalField`) follows its embedding `W(k)⟦u⟧ → A_inf` along a Kummer tower.
* Adapted from `New.Lift.KummerChart`, `New.Lift.KummerChart.differentBound` and
  `New.Lift.KummerChart.IsUnramified` in `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`, and from `New.Lift.Chart.IsChartOf` (the
  source of the field `exists_eq_of_fixes`) in `src/Lib/PadicHodge/Kisin/Charts.lean`. Here `j`
  and `ε` are parameters, and `IsUnramified` drops the redundant condition `d = 0`.
-/

public section

open Topology ValuativeRel _root_.WittVector
open scoped _root_.NormedField Valued

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- A *Kummer chart* of a group `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, relative to
a compatible system `ε ∈ 𝓞_ℂ_[p]♭` of primitive `p ^ n`-th roots of unity: a chart
`Λ⟦z⟧ ⊆ A_inf` with `Λ = W(𝔽_{p^f})` and a subgroup `Γ′` of index prime
to `p` such that `j(Γ′)` is exactly the set of elements of `G_p` fixing `Λ` and `θ(z)`, `Γ′`
contains all `g` with `j g` near `1`, and every `[ε] ^ l z` is `g(z)` for some `g ∈ Γ′`. -/
structure KummerChart {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (ε : PreTilt 𝓞_ℂ_[p] p) where
  /-- `ε` is a compatible system of primitive `p ^ n`-th roots of unity. -/
  isPrimitiveRootSystem : ε.IsPrimitiveRootSystem
  /-- The residue degree `f`: the constants are `Λ = W(𝔽_{p^f})`. -/
  f : ℕ
  /-- The chart `Λ⟦z⟧ ⊆ A_inf`, with ramification index `chart.e`. -/
  chart : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f
  /-- The subgroup `Γ′` of `Γ` attached to the chart. -/
  subgroup : Subgroup Γ
  /-- The index of `Γ′` in `Γ` is prime to `p` (in particular finite). -/
  index_coprime : subgroup.index.Coprime p
  /-- Every element of `j(Γ′)` fixes `Λ` pointwise and fixes `θ(z)`. -/
  fixes : ∀ g ∈ subgroup, FixesConstAndThetaZ chart (j g)
  /-- Every element of `G_p` fixing `Λ` pointwise and `θ(z)` lies in `j(Γ′)`. -/
  exists_eq_of_fixes : ∀ σ, FixesConstAndThetaZ chart σ → ∃ g ∈ subgroup, j g = σ
  /-- Every `g ∈ Γ` with `j g` close enough to `1` lies in `Γ′`. -/
  eventually_mem : ∀ᶠ g in Filter.comap j (𝓝 1), g ∈ subgroup
  /-- For every `l : ℕ`, some `g ∈ Γ′` moves `z` to `[ε] ^ l * z`. -/
  exists_map_z : ∀ l : ℕ, ∃ g ∈ subgroup,
    WittVector.map (PreTilt.map p (galoisEquiv (j g) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) chart.z =
      WittVector.teichmuller p ε ^ l * chart.z

namespace KummerChart

variable {Γ : Type*} [Group Γ] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ε : PreTilt 𝓞_ℂ_[p] p} (k : KummerChart j ε)

/-- The residue degree `f` of a Kummer chart is nonzero. -/
instance : NeZero k.f := ⟨k.chart.f_ne_zero⟩

/-- An element of `Γ` lies in the chart subgroup `Γ′` exactly when its image in `G_p` fixes the
constants `Λ` pointwise and fixes `θ(z)`. -/
theorem mem_subgroup_iff {g : Γ} : g ∈ k.subgroup ↔ FixesConstAndThetaZ k.chart (j g) := by
  refine ⟨k.fixes g, fun hg ↦ ?_⟩
  obtain ⟨g', hg', hj⟩ := k.exists_eq_of_fixes _ hg
  -- The kernel of `j` lies in `Γ′`, since `Γ′` contains a neighbourhood of `1` pulled back by `j`.
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp k.eventually_mem
  have hker : g'⁻¹ * g ∈ k.subgroup := hsub <| by
    rw [Set.mem_preimage]
    rw [map_mul, map_inv, hj, inv_mul_cancel]
    exact mem_of_mem_nhds ht
  simpa using k.subgroup.mul_mem hg' hker

/-- The number `d = 0` if the ramification index `e` of the chart is `1`, and `d = v_p(e) + 1`
otherwise. -/
def differentBound : ℕ := if k.chart.e = 1 then 0 else padicValNat p k.chart.e + 1

/-- Unfolding lemma for `differentBound`. -/
theorem differentBound_def :
    k.differentBound = if k.chart.e = 1 then 0 else padicValNat p k.chart.e + 1 := (rfl)

/-- `d = 0` exactly when the ramification index is `1`. -/
@[simp]
theorem differentBound_eq_zero_iff : k.differentBound = 0 ↔ k.chart.e = 1 := by
  rw [differentBound_def]
  split_ifs with h <;> simp [h]

/-- For `e ≠ 1`, `d = v_p(e) + 1`. -/
theorem differentBound_of_ne_one (h : k.chart.e ≠ 1) :
    k.differentBound = padicValNat p k.chart.e + 1 := by
  simp [differentBound_def, h]

/-- The Kummer chart is *unramified*: `E = z + p` and the ramification index `e` is `1`. -/
def IsUnramified : Prop :=
  k.chart.E = k.chart.z + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ∧ k.chart.e = 1

/-- Unfolding lemma for `IsUnramified`. -/
theorem isUnramified_iff : k.IsUnramified ↔
    k.chart.E = k.chart.z + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ∧ k.chart.e = 1 := Iff.rfl

/-- An unramified Kummer chart has `d = 0`. -/
theorem IsUnramified.differentBound_eq_zero {k : KummerChart j ε} (h : k.IsUnramified) :
    k.differentBound = 0 :=
  k.differentBound_eq_zero_iff.mpr h.2

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The Kummer chart of `G_K = Gal(PadicAlgCl p / K)`, for `K / ℚ_[p]` finite, with `j` the
inclusion into `G_p` and `Γ′ = G_K`, attached to a chart `c` with `θ(c.z) = π` a uniformizer of
`𝒪[K]` and to a compatible system `ε` of primitive `p ^ n`-th roots of unity. The two
conditions together give the stabiliser: the residue degree of `c` is `f(K / ℚ_[p])`, so `θ`
maps `Λ[1/p]` onto the maximal unramified subextension `K₀` of `K`, and `π` is a uniformizer, so
`K = K₀(π)`.
Hence the image of `G_K` in `G_p` is exactly the subgroup of elements fixing `Λ` pointwise and
fixing `θ(c.z) = π`; such elements need not fix `c.z` itself. -/
noncomputable def ofLocalField (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K))
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    KummerChart (AlgEquiv.restrictScalarsHom (S := K) ℚ_[p] :
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ε where
  isPrimitiveRootSystem := hε
  f := inertiaDegree ℚ_[p] K
  chart := c
  subgroup := ⊤
  index_coprime := by simp [Subgroup.index_top]
  fixes g _ := by
    rw [fixesConstAndThetaZ_iff_mem_embeddingSubgroup c hπ hθ,
      ← TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup]
    exact MonoidHom.mem_range.mpr ⟨g, rfl⟩
  exists_eq_of_fixes σ hσ := by
    have hmem := (fixesConstAndThetaZ_iff_mem_embeddingSubgroup c hπ hθ σ).mp hσ
    rw [← TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup] at hmem
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp hmem
    exact ⟨g, Subgroup.mem_top g, hg⟩
  eventually_mem := Filter.Eventually.of_forall Subgroup.mem_top
  exists_map_z l := by
    obtain ⟨g, hg⟩ := exists_algEquiv_map_z_eq_teichmuller_pow_mul c hπ hθ hε.untilt_eq_one l
    refine ⟨g, Subgroup.mem_top g, ?_⟩
    rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.galoisEquiv_restrictScalars]
    exact hg

section ofLocalField

variable (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)) {π : 𝒪[K]}
  (hπ : Irreducible π)
  (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
    ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
  {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

/-- The residue degree of `ofLocalField` is `f(K / ℚ_[p])`. -/
@[simp]
theorem ofLocalField_f : (ofLocalField c hπ hθ hε).f = inertiaDegree ℚ_[p] K := (rfl)

/-- The subgroup `Γ′` of `ofLocalField` is all of `G_K`. -/
@[simp]
theorem ofLocalField_subgroup : (ofLocalField c hπ hθ hε).subgroup = ⊤ := (rfl)

/-- The residue degree and chart of `ofLocalField` are `f(K / ℚ_[p])` and `c`, as a bundled
pair (the type of the chart depends on the residue degree). -/
theorem ofLocalField_sigma_chart :
    (⟨_, (ofLocalField c hπ hθ hε).chart⟩ : Σ f, TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) =
      ⟨_, c⟩ := (rfl)

/-- The element `z` of the chart of `ofLocalField` is `c.z`. -/
@[simp]
theorem ofLocalField_chart_z : (ofLocalField c hπ hθ hε).chart.z = c.z := (rfl)

/-- The ramification index of the chart of `ofLocalField` is `c.e`. -/
@[simp]
theorem ofLocalField_chart_e : (ofLocalField c hπ hθ hε).chart.e = c.e := (rfl)

/-- The Eisenstein element of the chart of `ofLocalField` is `c.E`. -/
@[simp]
theorem ofLocalField_chart_E : (ofLocalField c hπ hθ hε).chart.E = c.E := (rfl)

end ofLocalField

/-- For `K / ℚ_[p]` unramified and `ε` a compatible system of primitive roots of unity, the group
`G_K` has an unramified Kummer chart. -/
theorem exists_isUnramified_of_isUnramified [TauCeti.IsUnramified ℚ_[p] K]
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ k : KummerChart (AlgEquiv.restrictScalarsHom (S := K) ℚ_[p] :
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ε,
      k.IsUnramified := by
  obtain ⟨c, π, hπ, he, hE, -, hθ⟩ := exists_unramified_chart_of_isUnramified (p := p) (K := K)
  exact ⟨ofLocalField c hπ hθ hε, (isUnramified_iff _).mpr
    ⟨by simpa using hE, by simpa using he⟩⟩

end LocalField

end KummerChart

end TauCeti.PadicComplexInt
