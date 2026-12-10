/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.Finsupp.Pi
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.Ideal.Operations

/-!
# Saturated submodules cut out by the linear conditions that hold on them

A submodule `P` of a module `V` over a domain `R` is *saturated* when `r • v ∈ P` with `r ≠ 0`
forces `v ∈ P`, that is, when `P` is closed for `Submodule.saturation (nonZeroDivisors R)`.

Over a principal ideal domain, a saturated submodule `P` of a finitely generated module `V` is
cut out, modulo any ideal `I`, by the linear functionals that vanish on it: `v ∈ P ⊔ I • V`
exactly when `φ v ∈ I` for every `φ : V → R` with `φ(P) = 0`. Indeed `V ⧸ P` is finitely
generated and torsion-free, hence free, and its coordinate functionals detect `I • (V ⧸ P)`.

The main result is the analogue for a submodule `Z` of the module of all maps `Γ → X`, for a
type `Γ` and a finite free module `X` over a discrete valuation ring `O`: the conditions are the
*relations* `f : Γ →₀ End_O X`, a map `c : Γ → X` *obeys* `f` when
`∑_g f(g) (c g) = 0` (`Finsupp.linearCombination (Module.End O X) c f = 0`), and a relation
*holds on* `Z` when every member of `Z` obeys it. If `Z` is finitely generated and saturated,
then for `a ≠ 0` a map `y : Γ → X` lies in `Z ⊔ a • ⊤` exactly when `∑_g f(g) (y g) ∈ a • X` for
every relation `f` that holds on `Z`. In other words, the maps `Γ → X/aX` that obey every
relation holding on `Z` are the reductions modulo `a` of the members of `Z`. The index type `Γ`
may be infinite; the relations are finitely supported.

The proof evaluates `Z` on a finite set `F ⊆ Γ`. Saturation makes reduction modulo the maximal
ideal injective from `Z/𝔪Z` into the maps `Γ → X/𝔪X`, and `Z/𝔪Z` is Artinian, so the
restriction to some finite `F` is already injective on `Z/𝔪Z`; by induction on the valuation,
for that `F` a member of `Z` lies in `b • Z` as soon as its values on `F` lie in `b • X`
(`Submodule.exists_finset_forall_mem_smul`). The restriction of `Z` to `F` is then saturated in
`X^F`, the functional criterion applies on `F` and on each `F ∪ {g}`, and the members of `Z` it
gives agree modulo `a • Z`.

## Main results

* `Submodule.mem_sup_smul_top_iff_forall_dual_apply_mem`: over a principal ideal domain, for a
  saturated submodule `P` of a finitely generated module `V` and an ideal `I`,
  `v ∈ P ⊔ I • ⊤` if and only if `φ v ∈ I` for every linear functional `φ` vanishing on `P`.
* `Submodule.mem_smul_iff_forall_apply_mem_smul_top`: for a saturated submodule `Z` of the maps
  `Γ → X` and a nonzero divisor `b`, `z ∈ Z` lies in `b • Z` if and only if all of its values
  lie in `b • X`.
* `Submodule.exists_finset_forall_apply_mem_maximalIdeal_smul`: over a local ring with maximal
  ideal `𝔪`, for a finitely generated `Z ≤ (Γ → X)`, there is a finite `F ⊆ Γ` such that a
  member of `Z` with values in `𝔪 • X` on `F` has all of its values in `𝔪 • X`.
* `Submodule.exists_finset_forall_mem_smul`: over a discrete valuation ring, for a finitely
  generated saturated `Z ≤ (Γ → X)`, there is a finite `F ⊆ Γ` such that, for every `b ≠ 0`, a
  member of `Z` whose values on `F` lie in `b • X` lies in `b • Z`.
* `Submodule.mem_sup_smul_top_iff_forall_linearCombination_mem`: over a discrete valuation ring,
  for `X` finite free, `Z ≤ (Γ → X)` finitely generated and saturated, and `a ≠ 0`,
  `y ∈ Z ⊔ a • ⊤` if and only if `∑_g f(g) (y g) ∈ a • X` for every relation `f : Γ →₀ End_O X`
  that holds on `Z`.

## References

* S. Lang, *Algebra*, revised third edition, Graduate Texts in Mathematics 211, Springer, 2002,
  Chapter III, §7: finitely generated torsion-free modules over a principal ideal domain are free.
* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990: the source of the finite
  local condition `H¹_f`.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: the formal proof whose route these results follow.
-/

public section

open Function Pointwise IsLocalRing

namespace Submodule

section PrincipalIdealDomain

variable {R V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V]
  [Module R V] [Module.Finite R V] {P : Submodule R V}

/-- Over a principal ideal domain `R`, let `P` be a saturated submodule of a finitely generated
module `V` (`r • v ∈ P` with `r ≠ 0` implies `v ∈ P`) and `I` an ideal. Then `v ∈ P ⊔ I • ⊤` if
and only if `φ v ∈ I` for every linear functional `φ : V → R` that vanishes on `P`. -/
theorem mem_sup_smul_top_iff_forall_dual_apply_mem
    (hP : (saturation (nonZeroDivisors R)).IsClosed P) (I : Ideal R) {v : V} :
    v ∈ P ⊔ I • ⊤ ↔ ∀ φ : Module.Dual R V, P ≤ LinearMap.ker φ → φ v ∈ I := by
  have : Module.IsTorsionFree R (V ⧸ P) := isTorsionFree_quotient_iff.mpr fun r x hr ↦
    isClosed_saturation_iff.mp hP r hr.mem_nonZeroDivisors x
  let b := Module.Free.chooseBasis R (V ⧸ P)
  -- `v ∈ P ⊔ I • ⊤` says that the class of `v` lies in `I • (V ⧸ P)`.
  have hmk : v ∈ P ⊔ I • ⊤ ↔ P.mkQ v ∈ I • (⊤ : Submodule R (V ⧸ P)) := by
    simp only [← comap_map_mkQ, mem_comap, map_smul'', map_top, range_mkQ]
  rw [hmk]
  refine ⟨fun hv φ hφ ↦ ?_, fun h ↦ b.mem_smul_top_iff.mpr fun i ↦ ?_⟩
  · simpa using LinearMap.apply_mem_of_mem_smul_top (P.liftQ φ hφ) hv
  · simpa using h (b.coord i ∘ₗ P.mkQ) fun p hp ↦ by
      simp [(Submodule.Quotient.mk_eq_zero P).mpr hp]

end PrincipalIdealDomain

section Saturated

variable {O X Γ : Type*} [CommSemiring O] [AddCommMonoid X] [Module O X]
  {Z : Submodule O (Γ → X)}

/-- Let `Z` be a saturated submodule of the maps `Γ → X` and `b` a nonzero divisor. A member of
`Z` lies in `b • Z` if and only if all of its values lie in `b • X`. -/
theorem mem_smul_iff_forall_apply_mem_smul_top
    (hZ : (saturation (nonZeroDivisors O)).IsClosed Z) {b : O} (hb : b ∈ nonZeroDivisors O)
    {z : Γ → X} (hz : z ∈ Z) : z ∈ b • Z ↔ ∀ g, z g ∈ b • (⊤ : Submodule O X) := by
  simp only [mem_smul_top_iff_exists]
  rw [mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨w, _, hw⟩ g ↦ ⟨w g, by rw [← hw, Pi.smul_apply]⟩, fun h ↦ ?_⟩
  choose w hw using h
  have hbw : b • w = z := funext hw
  exact ⟨w, isClosed_saturation_iff.mp hZ b hb w (hbw ▸ hz), hbw⟩

end Saturated

/-- For a finitely generated submodule `Z` of the maps `Γ → X` over a local ring with maximal
ideal `𝔪`, there is a finite `F ⊆ Γ` such that a member of `Z` with values in `𝔪 • X` on `F` has
all of its values in `𝔪 • X`. -/
theorem exists_finset_forall_apply_mem_maximalIdeal_smul {O X Γ : Type*} [CommRing O]
    [IsLocalRing O] [AddCommGroup X] [Module O X] {Z : Submodule O (Γ → X)} (hfg : Z.FG) :
    ∃ F : Finset Γ, ∀ z ∈ Z, (∀ g ∈ F, z g ∈ maximalIdeal O • (⊤ : Submodule O X)) →
      ∀ g, z g ∈ maximalIdeal O • (⊤ : Submodule O X) := by
  classical
  have : Module.Finite O Z := Module.Finite.iff_fg.mpr hfg
  -- `Z ⧸ 𝔪Z` is a finite module over the residue field, hence Artinian.
  have : IsArtinianRing (O ⧸ maximalIdeal O) :=
    letI := Ideal.Quotient.field (maximalIdeal O)
    inferInstance
  have : IsArtinian (O ⧸ maximalIdeal O) (Z ⧸ (maximalIdeal O • ⊤ : Submodule O Z)) :=
    isArtinian_of_fg_of_artinian'
  have : IsArtinian O (Z ⧸ (maximalIdeal O • ⊤ : Submodule O Z)) :=
    isArtinian_of_surjective_algebraMap (R := O ⧸ maximalIdeal O) Ideal.Quotient.mk_surjective
  set N : Submodule O Z := maximalIdeal O • ⊤
  -- `K F` consists of the members of `Z` with values in `𝔪 • X` on `F`.
  let K : Finset Γ → Submodule O Z := fun F ↦
    ⨅ g ∈ F, (maximalIdeal O • ⊤ : Submodule O X).comap (LinearMap.proj g ∘ₗ Z.subtype)
  have hK {F : Finset Γ} {z : Z} :
      z ∈ K F ↔ ∀ g ∈ F, (z : Γ → X) g ∈ maximalIdeal O • (⊤ : Submodule O X) := by
    simp [K, mem_iInf]
  obtain ⟨_, ⟨F, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (Set.range fun F ↦ (K F).map N.mkQ) (Set.range_nonempty _)
  refine ⟨F, fun z hz hF g ↦ ?_⟩
  -- By minimality, enlarging `F` by `g` does not shrink the image of `K F` in `Z / 𝔪Z`.
  have heq : (K (insert g F)).map N.mkQ = (K F).map N.mkQ :=
    (map_mono (biInf_mono (Finset.subset_insert g F))).eq_of_not_lt (hmin _ ⟨_, rfl⟩)
  have hzK : N.mkQ ⟨z, hz⟩ ∈ (K (insert g F)).map N.mkQ := heq ▸ mem_map_of_mem (hK.mpr hF)
  obtain ⟨w, hw, hwz⟩ := mem_map.mp hzK
  have hzw : (⟨z, hz⟩ - w : Z) ∈ N := (Submodule.Quotient.eq N).mp hwz.symm
  simpa using add_mem (smul_top_le_comap_smul_top _ (LinearMap.proj g ∘ₗ Z.subtype) hzw)
    (hK.mp hw g (Finset.mem_insert_self g F))

section DiscreteValuationRing

variable {O X Γ : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup X]
  [Module O X] {Z : Submodule O (Γ → X)}

/-- Over a discrete valuation ring `O`, let `Z ≤ (Γ → X)` be finitely generated and saturated.
Then there is a finite `F ⊆ Γ` such that, for every `b ≠ 0`, a member of `Z` whose values on `F`
lie in `b • X` lies in `b • Z`. -/
theorem exists_finset_forall_mem_smul (hfg : Z.FG)
    (hZ : (saturation (nonZeroDivisors O)).IsClosed Z) :
    ∃ F : Finset Γ, ∀ ⦃b : O⦄, b ≠ 0 → ∀ z ∈ Z,
      (∀ g ∈ F, z g ∈ b • (⊤ : Submodule O X)) → z ∈ b • Z := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨F, hF⟩ := exists_finset_forall_apply_mem_maximalIdeal_smul (X := X) hfg
  rw [hϖ.maximalIdeal_eq, ideal_span_singleton_smul] at hF
  refine ⟨F, fun b hb ↦ ?_⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
  clear hb
  induction n with
  | zero =>
    refine fun z hz _ ↦
      (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨(↑u⁻¹ : O) • z, Z.smul_mem _ hz, ?_⟩
    simp [smul_smul]
  | succ n ih =>
    intro z hz hzF
    simp only [mem_smul_top_iff_exists] at hzF
    choose x hx using hzF
    -- The values of `z` on `F` are multiples of `ϖ`, so `z = ϖ • z'` with `z' ∈ Z`.
    have hϖF (g : Γ) (hg : g ∈ F) : ϖ • ((u * ϖ ^ n : O) • x g hg) = z g := by
      rw [← hx g hg, smul_smul, pow_succ]
      ring_nf
    obtain ⟨z', hz', rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp <|
      (mem_smul_iff_forall_apply_mem_smul_top hZ (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
        hz).mpr <| hF z hz fun g hg ↦ mem_smul_top_iff_exists.mpr ⟨_, hϖF g hg⟩
    -- On `F`, `z'` differs from a multiple of `u * ϖ ^ n` by a map `d` killed by `ϖ`, which
    -- lies in `Z` by saturation; `z' - d` has the same multiple by `ϖ`.
    classical
    let d : Γ → X := fun g ↦ if hg : g ∈ F then z' g - (u * ϖ ^ n : O) • x g hg else 0
    have hϖd : ϖ • d = 0 := funext fun g ↦ by
      by_cases hg : g ∈ F
      · simp [d, hg, smul_sub, hϖF g hg]
      · simp [d, hg]
    have hd : d ∈ Z := isClosed_saturation_iff.mp hZ ϖ
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero) d (hϖd ▸ zero_mem Z)
    obtain ⟨z'', hz'', hz''d⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp <|
      ih (z' - d) (sub_mem hz' hd) fun g hg ↦
        mem_smul_top_iff_exists.mpr ⟨x g hg, by simp [d, hg]⟩
    refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z'', hz'', ?_⟩
    -- `ϖ • z' = ϖ • (z' - d) = ϖ • ((u * ϖ ^ n) • z'')`.
    have hϖz' : ϖ • z' = ϖ • (z' - d) := by rw [smul_sub, hϖd, sub_zero]
    rw [hϖz', ← hz''d]
    module

/-- The step on one finite set: if `F` has the property of
`Submodule.exists_finset_forall_mem_smul`, then a map `y` with `∑_g f(g) (y g) ∈ a • X` for every
relation `f` that holds on `Z` agrees with a member of `Z` modulo `a` on `F`. -/
private theorem exists_mem_forall_sub_mem_smul_top [Module.Free O X] [Module.Finite O X]
    {F : Finset Γ} (hF : ∀ ⦃b : O⦄, b ≠ 0 → ∀ z ∈ Z,
      (∀ g ∈ F, z g ∈ b • (⊤ : Submodule O X)) → z ∈ b • Z) (a : O) {y : Γ → X}
    (hy : ∀ f : Γ →₀ Module.End O X, (∀ c ∈ Z, Finsupp.linearCombination _ c f = 0) →
      Finsupp.linearCombination _ y f ∈ a • (⊤ : Submodule O X)) :
    ∃ z ∈ Z, ∀ g ∈ F, y g - z g ∈ a • (⊤ : Submodule O X) := by
  classical
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨0, zero_mem Z, fun g _ ↦ Subsingleton.elim 0 (y g - 0) ▸ zero_mem _⟩
  let res : (Γ → X) →ₗ[O] (F → X) := LinearMap.funLeft O X (↑)
  -- The restriction of `Z` to `F` is saturated in `X^F`.
  have hP : (saturation (nonZeroDivisors O)).IsClosed (Z.map res) := by
    rw [isClosed_saturation_iff]
    rintro r hr u ⟨z, hz, hzu⟩
    have hr0 := nonZeroDivisors.ne_zero hr
    obtain ⟨z', hz', rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp <| hF hr0 z hz fun g hg ↦
      mem_smul_top_iff_exists.mpr ⟨u ⟨g, hg⟩, (congrFun hzu ⟨g, hg⟩).symm⟩
    rw [map_smul] at hzu
    exact ⟨z', hz', smul_right_injective (F → X) hr0 hzu⟩
  let e := Module.Free.chooseBasis O X
  obtain ⟨i⟩ := e.index_nonempty
  have hres : res y ∈ Z.map res ⊔ Ideal.span {a} • ⊤ := by
    refine (mem_sup_smul_top_iff_forall_dual_apply_mem hP _).mpr fun φ hφ ↦ ?_
    -- The functional `φ` gives the relation `c ↦ φ (c|_F) • e i`, which holds on `Z`.
    have hf := Finsupp.linearCombination_sum_single_comp_single F (φ.smulRight (e i))
    obtain ⟨x, hx⟩ := mem_smul_top_iff_exists.mp <| hy _ fun c hc ↦ by
      rw [hf, LinearMap.smulRight_apply]
      rw [LinearMap.mem_ker.mp (hφ (mem_map_of_mem (f := res) hc)), zero_smul]
    rw [hf, LinearMap.smulRight_apply] at hx
    exact Ideal.mem_span_singleton'.mpr ⟨e.coord i x, by
      simpa [mul_comm, res] using congrArg (e.coord i) hx⟩
  rw [ideal_span_singleton_smul] at hres
  obtain ⟨_, ⟨z, hz, rfl⟩, _, hw, hzw⟩ := mem_sup.mp hres
  obtain ⟨w, rfl⟩ := mem_smul_top_iff_exists.mp hw
  refine ⟨z, hz, fun g hg ↦ mem_smul_top_iff_exists.mpr ⟨w ⟨g, hg⟩, ?_⟩⟩
  have hzwg := congrFun hzw ⟨g, hg⟩
  simp only [res, Pi.add_apply, Pi.smul_apply, LinearMap.funLeft_apply] at hzwg
  rw [← hzwg, add_sub_cancel_left]

/-- **A saturated module of maps is cut out modulo `a` by the relations that hold on it.** Let `O`
be a discrete valuation ring, `X` a finite free `O`-module, `Γ` a type and `Z ≤ (Γ → X)` a
finitely generated saturated submodule (`r • c ∈ Z` with `r ≠ 0` implies `c ∈ Z`). For `a ≠ 0`,
a map `y : Γ → X` lies in `Z ⊔ a • ⊤` if and only if `∑_g f(g) (y g) ∈ a • X` for every relation
`f : Γ →₀ End_O X` that holds on `Z`, that is, with `∑_g f(g) (c g) = 0` for every `c ∈ Z`. -/
theorem mem_sup_smul_top_iff_forall_linearCombination_mem [Module.Free O X] [Module.Finite O X]
    (hfg : Z.FG) (hZ : (saturation (nonZeroDivisors O)).IsClosed Z) {a : O} (ha : a ≠ 0)
    {y : Γ → X} :
    y ∈ Z ⊔ a • ⊤ ↔ ∀ f : Γ →₀ Module.End O X,
      (∀ c ∈ Z, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) y f ∈ a • (⊤ : Submodule O X) := by
  refine ⟨fun hy f hf ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨z, hz, _, hw, rfl⟩ := mem_sup.mp hy
    obtain ⟨w, rfl⟩ := mem_smul_top_iff_exists.mp hw
    have hzf := hf z hz
    rw [Finsupp.linearCombination_apply] at hzf ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ a, Finsupp.sum_add, hzf,
      zero_add, ← Finsupp.smul_sum]
    exact mem_smul_top_iff_exists.mpr ⟨_, rfl⟩
  classical
  obtain ⟨F, hF⟩ := exists_finset_forall_mem_smul hfg hZ
  obtain ⟨z, hz, hzF⟩ := exists_mem_forall_sub_mem_smul_top hF a hy
  -- On each `F ∪ {g}`, `y` agrees modulo `a` with some `z_g ∈ Z`, and `z_g - z ∈ a • Z`.
  choose zg hzg hzgF using fun g : Γ ↦ exists_mem_forall_sub_mem_smul_top (F := insert g F)
    (fun b hb c hc h ↦ hF hb c hc fun g' hg' ↦ h g' (Finset.mem_insert_of_mem hg')) a hy
  have key (g : Γ) : y g - z g ∈ a • (⊤ : Submodule O X) := by
    have hsub : zg g - z ∈ a • Z := hF ha _ (sub_mem (hzg g) hz) fun g' hg' ↦ by
      simpa using sub_mem (hzF g' hg') (hzgF g g' (Finset.mem_insert_of_mem hg'))
    obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hsub
    have hwg : zg g g - z g = a • w g := by rw [← Pi.sub_apply, ← hw, Pi.smul_apply]
    rw [← sub_add_sub_cancel _ (zg g g), hwg]
    exact add_mem (hzgF g g (Finset.mem_insert_self g F)) (mem_smul_top_iff_exists.mpr ⟨w g, rfl⟩)
  simp only [mem_smul_top_iff_exists] at key
  choose x hx using key
  have hyz : y = z + a • x := by
    ext g
    simp [hx]
  exact hyz ▸ add_mem (mem_sup_left hz) (mem_sup_right (mem_smul_top_iff_exists.mpr ⟨x, rfl⟩))

end DiscreteValuationRing

end Submodule
