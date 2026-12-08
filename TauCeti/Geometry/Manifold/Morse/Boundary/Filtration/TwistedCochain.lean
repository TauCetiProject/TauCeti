/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain

/-!
# Band duality for Morse cochains with values in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, not assumed
orientable, `X` a pseudo-gradient adapted to `f` with orientation data `𝔬`, and `L` a local
coefficient system of modules on `M`. This file filters the Morse cochains of `f` with values in
`L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`) by critical values, and proves
that the duality of these cochains with the Morse chains of `-f` with coefficients in
`L ⊗ o(TM)` respects the filtration. It is the Morse-theoretic counterpart of Poincaré–Lefschetz
duality `H^k(W, W₀; L) ≅ H_{n-k}(W, W₁; L ⊗ o(TM))` for a band `W = {a ≤ f ≤ b}` between regular
values, with `W₀ = {f = a}` and `W₁ = {f = b}`.

* **The coboundary raises the critical value.** A trajectory from `p` to `q` has `f q < f p`, so
  the component `L(q) → L(p)` of the coboundary vanishes as soon as `f p ≤ f q`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundaryMap_eq_zero_of_value_le`).
* **Value-filtered chain data.** So the coboundary, with the critical points valued by the critical
  values of `-f` and graded by their Morse indices, is value-filtered chain data
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainFilteredChainData`). Its complex with
  values in an order-connected set `s` (`TauCeti.ValueFilteredChainData.complexOn`) is the **Morse
  cochain complex with values in `L` of the critical points `p` with `-f p ∈ s`**. For `s = univ`
  it is the whole Morse cochain complex with values in `L`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplexOnUnivIso`). For
  `s = Ico (-b) (-a)` it is the band of the critical points with `a < f p ≤ b`: the cochains on
  the sublevel `{f ≤ b}` vanishing on the sublevel `{f ≤ a}`, whose cohomology is the Morse
  cohomology of the pair `({f ≤ b}, {f ≤ a})`. The value is that of `-f` so that the subcomplexes
  of `ValueFilteredChainData`, the cochains supported on a lower part of the values of `-f`, are
  the cochains vanishing on a sublevel of `f`, as relative cochains do.
* **Duality.** Reading a cochain of `f` as a chain of `-f`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainToNegChain`) preserves the critical points
  and their values for `-f`, so for every order-connected `s` and `i + k = n` it identifies the
  cohomology in degree `i` of the cochain complex of `f` with values in `L` and in `s` with the
  Morse homology in degree `k` of `-f` with coefficients in `L ⊗ o(TM)` and values in `s`
  (`IsMorseSmale.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).
  For `s = Ico (-b) (-a)` the right side is the Morse homology of the pair of superlevels
  `({f > a}, {f > b})`, read through `-f`; for regular values `a < b` these model the pairs
  `(W, W₀)` and `(W, W₁)` above, the trajectories of `X` leaving the band through `W₀` and those of
  `-X` through `W₁`. As for the duality of the whole complexes
  (`IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology`),
  the statement takes the hypothesis that the coboundary of `f` squares to zero, which builds the
  complexes.

The comparison itself is the general fact that a linear equivalence of value-filtered chain data
which preserves the values, shifts the degrees by a constant and intertwines the differentials
identifies the cohomology of their complexes with values in any order-connected set
(`TauCeti.ValueFilteredChainData.complexOnHomologyEquivOfLinearEquiv`). It is stated first for any
local system `N` whose boundary for `-f` matches the coboundary of `f`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainCohomologyOnEquivNegHomologyOn`). Identifying
these Morse groups with the singular (co)homology of the pairs with local coefficients is not
part of this file.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedMorseCoboundaryMap_eq_zero_of_value_le`: the coboundary raises the critical value.
* `twistedMorseCochainFilteredChainData`: the coboundary as value-filtered chain data;
  `twistedMorseCochainComplexOnUnivIso`: with all values, its complex is
  `twistedMorseCochainComplex`.
* `twistedMorseCochainToNegChainEquiv`: reading cochains of `f` as chains of `-f`, as a linear
  equivalence; `twistedMorseCochainToNegChainEquiv_restrict`: it preserves the critical values of
  `-f`.
* `twistedMorseCochainCohomologyOnEquivNegHomologyOn`,
  `twistedMorseCochainCohomologyOnEquivNegHomologyOn_homologyπ`: band duality for a boundary of `-f`
  matching the coboundary of `f`, and its value on classes.
* `IsMorseSmale.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn`: band duality with
  values in `L` and coefficients in `L ⊗ o(TM)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` and duality) and §6.4
  (the filtration by critical values).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.3 (Poincaré–Lefschetz
  duality) and §3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u w uE uM

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The coboundary raises the critical value -/

section Filtration

variable {R : Type u} [Ring R] {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)}

/-- **A nonzero component of the coboundary raises the critical value**: a trajectory from `p` to
`q` has `f q < f p`. -/
theorem value_lt_of_twistedMorseCoboundaryMap_ne_zero {q p : criticalPoints 𝓘(ℝ, E) f}
    (h : hX.twistedMorseCoboundaryMap 𝔬 L q p ≠ 0) : f q < f p := by
  by_contra hle
  refine h ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [twistedMorseCoboundaryMap_of_morseIndex_eq_add_one hpq]
    refine finsum_eq_zero_of_forall_eq_zero fun y ↦ (hle ?_).elim
    refine hX.value_lt_of_mem_morseTrajectorySlice (fun he ↦ ?_) y.property
    obtain rfl : p = q := Subtype.ext he
    omega
  · exact twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq

/-- **The component of the coboundary from `q` to `p` vanishes unless the critical value
rises.** -/
theorem twistedMorseCoboundaryMap_eq_zero_of_value_le {q p : criticalPoints 𝓘(ℝ, E) f}
    (hpq : f p ≤ f q) : hX.twistedMorseCoboundaryMap 𝔬 L q p = 0 := by
  by_contra hne
  exact (value_lt_of_twistedMorseCoboundaryMap_ne_zero hne).not_ge hpq

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- The `p`-component of the coboundary of a cochain vanishing at every critical point below `p`
is zero. -/
theorem twistedMorseCoboundary_apply_eq_zero_of_forall
    {a : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))}
    {p : criticalPoints 𝓘(ℝ, E) f} (h : ∀ q, a q ≠ 0 → f p ≤ f q) :
    hX.twistedMorseCoboundary 𝔬 L hf a p = 0 := by
  rw [twistedMorseCoboundary_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  by_cases ha : a q = 0
  · rw [ha, map_zero]
  · rw [twistedMorseCoboundaryMap_eq_zero_of_value_le (h q ha), LinearMap.zero_apply]

/-! ### Value-filtered chain data -/

variable (hX 𝔬 L) in
/-- **The coboundary with values in `L` as value-filtered chain data**, when it squares to zero:
the critical points are valued by their critical values for `-f` and graded by their Morse
indices, and the coboundary raises the critical value of `f`. Its complex with values in an
order-connected set `s` (`TauCeti.ValueFilteredChainData.complexOn`) is the Morse cochain complex
with values in `L` of the critical points `p` with `-f p ∈ s`; for `s = univ` it is
`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`
(`twistedMorseCochainComplexOnUnivIso`). -/
def twistedMorseCochainFilteredChainData
    (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0) :
    ValueFilteredChainData R
      (fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M))) ℝ where
  value p := -f p
  degree p := (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ)
  d := hX.twistedMorseCoboundary 𝔬 L hf
  isHomogeneous_d :=
    twistedMorseCochainGrading_eq_piDegreePiece (E := E) f L ▸
      isHomogeneous_twistedMorseCoboundary hf
  d_comp_d := hδ
  d_apply_eq_zero_of_forall _ _ h :=
    twistedMorseCoboundary_apply_eq_zero_of_forall hf fun q hq ↦ neg_le_neg_iff.1 (h q hq)

variable (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

@[simp]
theorem twistedMorseCochainFilteredChainData_value (p : criticalPoints 𝓘(ℝ, E) f) :
    (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).value p = -f p :=
  (rfl)

@[simp]
theorem twistedMorseCochainFilteredChainData_degree (p : criticalPoints 𝓘(ℝ, E) f) :
    (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).degree p =
      (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) :=
  (rfl)

/-- The degree of the coboundary as value-filtered chain data is the Morse index, as a
function. -/
theorem twistedMorseCochainFilteredChainData_degree_eq :
    (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).degree =
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) :=
  funext (twistedMorseCochainFilteredChainData_degree hf hδ)

@[simp]
theorem twistedMorseCochainFilteredChainData_d :
    (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).d = hX.twistedMorseCoboundary 𝔬 L hf :=
  (rfl)

/-- **The Morse cochain complex with all critical values is the Morse cochain complex with values
in `L`.** In each degree it is the identity on cochains. -/
def twistedMorseCochainComplexOnUnivIso :
    (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn univ ≅
      hX.twistedMorseCochainComplex 𝔬 L hf hδ :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    (((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOnXEquiv univ n).trans
      ((LinearEquiv.ofEq _ _ (by
        rw [ValueFilteredChainData.gradingOn_univ, twistedMorseCochainGrading_eq_piDegreePiece,
          twistedMorseCochainFilteredChainData_degree_eq])).trans
        (twistedMorseCochainComplexXEquiv hf hδ n).symm)).toModuleIso) <| by
    rintro i j (rfl : i + 1 = j)
    ext c
    refine (twistedMorseCochainComplexXEquiv hf hδ (i + 1)).injective (Subtype.ext ?_)
    simp [twistedMorseCochainComplexXEquiv_d_of_add_one_eq,
      ValueFilteredChainData.complexOnXEquiv_d_of_add_one_eq]

/-- The identification of the Morse cochain complex with all critical values with the Morse
cochain complex with values in `L` sends a cochain to the same cochain. -/
@[simp]
theorem twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexOnUnivIso_hom_f_apply (n : ℤ)
    (c : ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn univ).X n) :
    (twistedMorseCochainComplexXEquiv hf hδ n
        ((twistedMorseCochainComplexOnUnivIso hf hδ).hom.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOnXEquiv univ n c := by
  simp [twistedMorseCochainComplexOnUnivIso]

/-- The inverse identification of the Morse cochain complex with values in `L` with the Morse
cochain complex with all critical values sends a cochain to the same cochain. -/
@[simp]
theorem complexOnXEquiv_twistedMorseCochainComplexOnUnivIso_inv_f_apply (n : ℤ)
    (c : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X n) :
    ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOnXEquiv univ n
        ((twistedMorseCochainComplexOnUnivIso hf hδ).inv.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      twistedMorseCochainComplexXEquiv hf hδ n c := by
  simp [twistedMorseCochainComplexOnUnivIso]

end Filtration

/-! ### Band duality with a matching boundary of `-f` -/

section Comparison

variable {S : Type u} [Ring S] {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {𝔬' : MorseOrientation (-f) (-X)} (hf : IsMorse 𝓘(ℝ, E) f)
  {L N : LocalCoefficientSystem.{u, uM, w} S (TopCat.of M)}
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] L.obj (FundamentalGroupoid.mk (q : M)))

/-- **Cochains of `f` are chains of `-f`**: `twistedMorseCochainToNegChain` as a linear
equivalence. -/
def twistedMorseCochainToNegChainEquiv :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) ≃ₗ[S]
      ((q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) :=
  LinearEquiv.ofBijective (twistedMorseCochainToNegChain e)
    ⟨twistedMorseCochainToNegChain_injective e, twistedMorseCochainToNegChain_surjective e⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
@[simp]
theorem coe_twistedMorseCochainToNegChainEquiv :
    ⇑(twistedMorseCochainToNegChainEquiv (f := f) e) = twistedMorseCochainToNegChain e :=
  (rfl)

variable (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg q)
          (Set.equivOfEq criticalPoints_neg p) (e q (c q)))
  (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)
  (hsq' : (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg ∘ₗ
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg = 0)

/-- **Reading cochains of `f` as chains of `-f` preserves the critical values of `-f`**: it
commutes with the projections onto the critical points with value in `s` for `-f`. -/
theorem twistedMorseCochainToNegChainEquiv_restrict (s : Set ℝ)
    (a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseCochainToNegChainEquiv e
        ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).restrict s a) =
      ((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').restrict s
        (twistedMorseCochainToNegChainEquiv e a) := by
  rw [coe_twistedMorseCochainToNegChainEquiv]
  funext q
  refine (e q).injective ?_
  rw [apply_twistedMorseCochainToNegChain_apply]
  by_cases hq : -f q ∈ s
  · rw [ValueFilteredChainData.restrict_apply_of_mem _ (by simpa using hq),
      ValueFilteredChainData.restrict_apply_of_mem _ (by simpa using hq),
      apply_twistedMorseCochainToNegChain_apply]
  · rw [ValueFilteredChainData.restrict_apply_of_notMem _ (by simpa using hq),
      ValueFilteredChainData.restrict_apply_of_notMem _ (by simpa using hq), smul_zero, map_zero]
    -- The two zeros lie in the fibres of `L` at `q`, read as a critical point of `-f` and of `f`.
    -- These fibres agree, and so do their zeros, because `↑(Set.equivOfEq _ q) = ↑q` holds by
    -- `rfl` (`Set.equivOfEq_apply`).
    rfl

include hf in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Reading cochains of `f` as chains of `-f` shifts the degree by `-n`**: a cochain of `f` lies
in degree `k` exactly when the chain of `-f` read from it lies in cohomological degree `k - n`, the
critical points of index `k` for `f` having index `n - k` for `-f`. -/
theorem twistedMorseCochainToNegChain_mem_twistedMorseGrading_iff {k : ℤ}
    {a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    twistedMorseCochainToNegChain e a ∈
        twistedMorseGrading (-f) N (k + -(Module.finrank ℝ E : ℤ)) ↔
      a ∈ twistedMorseCochainGrading f L k := by
  refine ⟨fun ha ↦ ?_, twistedMorseCochainToNegChain_mem hf e rfl⟩
  obtain ⟨b, hb, hba⟩ := exists_twistedMorseCochainToNegChain_eq hf e rfl ha
  rwa [← twistedMorseCochainToNegChain_injective e hba]

/-- **Reading cochains of `f` as chains of `-f` shifts the filtered degree by `-n`**: in the
gradings of the value-filtered chain data, a cochain of `f` lies in degree `k` exactly when the
chain of `-f` read from it lies in degree `k - n`. -/
theorem twistedMorseCochainToNegChainEquiv_mem_piDegreePiece_iff (k : ℤ)
    (a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseCochainToNegChainEquiv e a ∈ piDegreePiece S _
        ((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').degree
        (k + -(Module.finrank ℝ E : ℤ)) ↔
      a ∈ piDegreePiece S _ (hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).degree k := by
  -- The degree of the chain data of `-f` is minus its Morse index.
  have h : ((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').degree =
      fun q : criticalPoints 𝓘(ℝ, E) (-f) ↦ -(manifoldMorseIndex 𝓘(ℝ, E) (-f) q : ℤ) :=
    funext fun q ↦ by simp
  rw [coe_twistedMorseCochainToNegChainEquiv, h, ← twistedMorseGrading_eq_piDegreePiece]
  exact (twistedMorseCochainToNegChain_mem_twistedMorseGrading_iff hf e).trans
    (by rw [twistedMorseCochainGrading_eq_piDegreePiece,
      twistedMorseCochainFilteredChainData_degree_eq])

include htr in
/-- **Reading cochains of `f` as chains of `-f` carries the coboundary to the boundary**, as
differentials of the value-filtered chain data. -/
theorem twistedMorseCochainToNegChainEquiv_d (a : (p : criticalPoints 𝓘(ℝ, E) f) →
      L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseCochainToNegChainEquiv e ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).d a) =
      ((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').d
        (twistedMorseCochainToNegChainEquiv e a) := by
  rw [coe_twistedMorseCochainToNegChainEquiv, twistedMorseCochainFilteredChainData_d,
    twistedMorseFilteredChainData_d]
  exact (twistedMorseBoundary_neg_twistedMorseCochainToNegChain hf e htr a).symm

include htr in
/-- **Band duality for a matching boundary of `-f`.** If, under identifications `e` of the fibres
of `N` at the critical points with those of `L`, the boundary of `-f` with coefficients in `N` is
the coboundary of `f` with values in `L` up to the sign `(-1) ^ ind_f p`, then for every
order-connected set `s` and `i + k = n`, reading cochains of `f` as chains of `-f` identifies the
cohomology in degree `i` of the Morse cochain complex of `f` with values in `L` of the critical
points `p` with `-f p ∈ s` with the Morse homology in degree `k`, the cohomology in degree `-k`, of
the Morse complex of `-f` with coefficients in `N` of the same critical points. For `s = univ` these
are the complexes of `twistedMorseCochainCohomologyEquivNegHomology`; for `s = Ico (-b) (-a)` it
identifies the Morse cohomology of the pair `({f ≤ b}, {f ≤ a})` with the Morse homology of the
pair of superlevels `({f > a}, {f > b})`, read through `-f`. -/
def twistedMorseCochainCohomologyOnEquivNegHomologyOn (s : Set ℝ) [s.OrdConnected] {i k : ℤ}
    (hik : i + k = Module.finrank ℝ E) :
    ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn s).homology i ≃ₗ[S]
      (((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').complexOn s).homology (-k) :=
  ValueFilteredChainData.complexOnHomologyEquivOfLinearEquiv
    (twistedMorseCochainToNegChainEquiv_restrict hf e hδ hsq' s)
    (twistedMorseCochainToNegChainEquiv_mem_piDegreePiece_iff hf e hδ hsq')
    (twistedMorseCochainToNegChainEquiv_d hf e htr hδ hsq') (by omega)

/-- **Band duality for a matching boundary of `-f` on classes.** For `i + k = n`, the
identification `twistedMorseCochainCohomologyOnEquivNegHomologyOn` sends the class of a cocycle `a`
of `f` with values in `s` to the class of the cycle of `-f` read off from `a`. -/
theorem twistedMorseCochainCohomologyOnEquivNegHomologyOn_homologyπ (s : Set ℝ) [s.OrdConnected]
    {i k : ℤ} (hik : i + k = Module.finrank ℝ E)
    (x : ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn s).cycles i) :
    twistedMorseCochainCohomologyOnEquivNegHomologyOn hf e htr hδ hsq' s hik
        (((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn s).homologyπ i x) =
      (((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').complexOn s).homologyπ (-k)
        ((((hX.neg hf).twistedMorseFilteredChainData 𝔬' N hf.neg hsq').complexOn s).liftCycles
          (((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn s).iCycles i ≫
            ValueFilteredChainData.complexOnHomOfLinearEquiv
              (twistedMorseCochainToNegChainEquiv e)
              (twistedMorseCochainToNegChainEquiv_restrict hf e hδ hsq' s)
              (twistedMorseCochainToNegChainEquiv_mem_piDegreePiece_iff hf e hδ hsq') i (-k))
          (-k + 1) (by simp) (by
            rw [Category.assoc, ← ValueFilteredChainData.d_comp_complexOnHomOfLinearEquiv _ _
              (twistedMorseCochainToNegChainEquiv_d hf e htr hδ hsq') rfl rfl,
              HomologicalComplex.iCycles_d_assoc, Limits.zero_comp]) x) :=
  ValueFilteredChainData.complexOnHomologyEquivOfLinearEquiv_homologyπ _ _ _ _ x

end Comparison

/-! ### Band duality with coefficients in `L ⊗ o(TM)` -/

section TensorSign

open MonoidalCategory

variable {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))
  {S : Type (max uM uE)} [CommRing S]
  (L : LocalCoefficientSystem.{max uM uE, uM, max uM uE} S (TopCat.of M))
  (hMS : hX.IsMorseSmale)
  (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

/-- **Poincaré–Lefschetz duality for the bands of a Morse function, with values in a local
system.** On a compact manifold of dimension `n`, not assumed orientable, for every
order-connected set `s` and `i + k = n`, the cohomology in degree `i` of the Morse cochain complex
of `f` with values in `L` of the critical points `p` with `-f p ∈ s` is isomorphic to the Morse
homology in degree `k` of `-f`, for the pseudo-gradient `-X` and the orientation data
`𝔬.neg hf o'`, with coefficients in `L ⊗ o(TM)`, of the same critical points. For
`s = Ico (-b) (-a)` with regular values `a < b`, this is the Morse-theoretic form of
`H^i(W, W₀; L) ≅ H_k(W, W₁; L ⊗ o(TM))` for the band `W = {a ≤ f ≤ b}` with `W₀ = {f = a}` and
`W₁ = {f = b}`. This is conditional on the hypothesis `hδ` that the coboundary of `f` with values in
`L` squares to zero; the boundary of `-f` then squares to zero too
(`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign`). -/
def IsMorseSmale.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn (s : Set ℝ)
    [s.OrdConnected] {i k : ℤ} (hik : i + k = Module.finrank ℝ E) :
    ((hX.twistedMorseCochainFilteredChainData 𝔬 L hf hδ).complexOn s).homology i ≃ₗ[S]
      (((hX.neg hf).twistedMorseFilteredChainData (𝔬.neg hf o')
        (L ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))) hf.neg
        ((hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign 𝔬 hf o'
          L).1 hδ)).complexOn s).homology (-k) :=
  twistedMorseCochainCohomologyOnEquivNegHomologyOn hf _
    (htr := hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o' L) (hδ := hδ)
    (hsq' := _) s hik

/-- Band duality with values in `L` is `twistedMorseCochainCohomologyOnEquivNegHomologyOn` for the
fibre identifications `tensorSignLocalSystemFiberEquiv` of `L ⊗ o(TM)` with `L` at the critical
points; it is computed on classes by `twistedMorseCochainCohomologyOnEquivNegHomologyOn_homologyπ`.
-/
theorem IsMorseSmale.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn_def (s : Set ℝ)
    [s.OrdConnected] {i k : ℤ} (hik : i + k = Module.finrank ℝ E) :
    hMS.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn 𝔬 hf o' L hδ s hik =
      twistedMorseCochainCohomologyOnEquivNegHomologyOn hf _
        (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o' L) hδ
        ((hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign 𝔬 hf o'
          L).1 hδ) s hik := by
  rw [IsMorseSmale.twistedMorseCochainCohomologyOnEquivNegTensorSignHomologyOn]

end TensorSign

end IsAdaptedPseudoGradient

end TauCeti
