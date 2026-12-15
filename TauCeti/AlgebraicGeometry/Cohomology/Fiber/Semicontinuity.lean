/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-!
# Semicontinuity of fibre cohomology over a locally Noetherian base

Let `f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `M` a coherent sheaf
on `X` whose stalks are flat over the local rings of `X`, for instance a locally free sheaf of
finite rank. Then `M` is flat over `S`, and for every `n` the function
`s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` on `S` is upper semicontinuous
(`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`). If the cohomology
of every fibre vanishes in degrees `≥ n`, the Euler characteristic
`s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` is locally constant on `S`
(`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`). Here
`X_s = X ×_S Spec κ(s)` is the scheme-theoretic fibre `f.fiber s`.

Over an affine base these are the semicontinuity theorem
`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber` and its Euler
characteristic companion `TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`.
Both conclusions are local on `S`. Over an affine open `U ≅ Spec R` of `S`, the restriction of
`f` to `f⁻¹ U` is a base change of `f`, so its fibres are those of `f` over the points of `U`
(`CategoryTheory.IsPullback.fiberCohomologyFinrank_baseChange`); it is proper and flat over the
Noetherian ring `R`, the restriction of `M` is flat over `R`
(`AlgebraicGeometry.Scheme.Modules.flat_stalk_restrict`) and has finitely generated cohomology
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`), and its fibres are the
concrete fibres of the affine statements
(`AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`: the semicontinuity
  theorem over a locally Noetherian base;
* `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`: local constancy of the
  Euler characteristic of the fibres over a locally Noetherian base.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.8.
* D. Mumford, *Abelian Varieties*, §5, Corollaries (a) and (b).
* [The Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN), semicontinuity,
  and [Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T), the Euler characteristic.
-/

public section

noncomputable section

open CategoryTheory Limits Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

section Chart

variable {U : S.Opens} (hU : IsAffineOpen U)

/-- The restriction of `f` over an affine open `U` of `S`, as a morphism to `Spec Γ(S, U)`. -/
private abbrev chart : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of Γ(S, U)) :=
  f ∣_ U ≫ hU.isoSpec.hom

/-- The restriction of `f` over an affine open `U` is the base change of `f` along
`Spec Γ(S, U) ≅ U ⊆ S`. -/
private lemma isPullback_chart : IsPullback (f ⁻¹ᵁ U).ι (chart f hU) f hU.fromSpec := by
  have H := (isPullback_morphismRestrict f U).flip.paste_vert
    (IsPullback.of_vert_isIso (fst := U.ι) (snd := hU.isoSpec.hom) (f := 𝟙 S)
      (g := hU.fromSpec) ⟨by simp [hU.isoSpec_hom_fromSpec]⟩)
  rwa [Category.comp_id] at H

variable [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]

/-- The fibre cohomology finranks of the restriction of `M` over an affine open `U` are those of
`M` at the corresponding points of `U`. -/
private lemma fiberCohomologyFinrank_chart (n : ℕ) (q : Spec (.of Γ(S, U))) :
    Scheme.Modules.fiberCohomologyFinrank (M.restrict (f ⁻¹ᵁ U).ι) (chart f hU) n q =
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  rw [Scheme.Modules.fiberCohomologyFinrank_congr
    ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)]
  exact (isPullback_chart f hU).fiberCohomologyFinrank_baseChange M n q

/-- The cohomology of the restriction of `M` over an affine open `U` on its fibres vanishes
exactly where that of `M` vanishes on the fibres at the corresponding points of `U`. -/
private lemma subsingleton_cohomology_fiber_chart (n : ℕ) (q : Spec (.of Γ(S, U))) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((chart f hU).fiberι q)).obj
        (M.restrict (f ⁻¹ᵁ U).ι)) n) ↔
      Subsingleton
        (Cohomology ((Scheme.Modules.pullback (f.fiberι (hU.fromSpec q))).obj M) n) := by
  let := (chart f hU).fiberOverSpecResidueField q
  let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ((Spec (.of Γ(S, U))).residueField q)
    ((Scheme.Modules.pullback ((chart f hU).fiberι q)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app M)) n
  rw [e.toEquiv.subsingleton_congr]
  exact (isPullback_chart f hU).subsingleton_cohomology_fiber_baseChange_iff M n q

end Chart

/-- The truncated Euler characteristic of `M` on the fibre of `f` at `s` is the alternating sum of
the fibre cohomology finranks. -/
private lemma eulerCharBelow_fiber_eq_sum (M : X.Modules) (n : ℕ) (s : S) :
    letI := f.fiberOverSpecResidueField s
    Scheme.Modules.eulerCharBelow (S.residueField s) (f.fiber s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n =
      ∑ i ∈ Finset.range n, (-1) ^ i * (Scheme.Modules.fiberCohomologyFinrank M f i s : ℤ) := by
  simp only [Scheme.Modules.eulerCharBelow_def, Scheme.Modules.fiberCohomologyFinrank_def]

section Main

variable [IsProper f] [Flat f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
  (hM : ∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x))

include hM in
/-- Over an affine open `U` of `S`, the restriction of `M` to `f⁻¹ U`, a scheme over
`Spec Γ(S, U)`, satisfies the hypotheses of the affine semicontinuity theorems. -/
private lemma chart_hypotheses {U : S.Opens} (hU : IsAffineOpen U) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
    IsNoetherianRing Γ(S, U) ∧ IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) ∧
      CompactSpace (f ⁻¹ᵁ U) ∧
      IsAffineHom (pullback.diagonal (terminal.from (f ⁻¹ᵁ U).toScheme)) ∧
      (∀ y, Module.Flat Γ(S, U) ((M.restrict (f ⁻¹ᵁ U).ι).presheaf.stalk y)) ∧
      ∀ i, Module.Finite Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) i) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  have H := isPullback_chart f hU
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    MorphismProperty.of_isPullback H inferInstance
  have : Flat ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    MorphismProperty.of_isPullback H inferInstance
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))]
    infer_instance
  have : (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation :=
    inferInstanceAs (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨inferInstance, inferInstance,
    QuasiCompact.compactSpace_of_compactSpace ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))),
    inferInstance, fun y ↦ ?_, Scheme.Modules.finite_cohomology_of_isProper Γ(S, U) _⟩
  have := hM ((f ⁻¹ᵁ U).ι y)
  have := Scheme.Modules.flat_stalk_restrict (f ⁻¹ᵁ U).ι M y
  exact (M.restrict (f ⁻¹ᵁ U).ι).flat_stalk_over_base Γ(S, U) y

include hM in
/-- Over an affine open `U` of `S`, the fibre cohomology finranks of `M` are upper semicontinuous
on `Spec Γ(S, U) ≅ U`. -/
private lemma upperSemicontinuous_fiberCohomologyFinrank_fromSpec {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ) :
    UpperSemicontinuous fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  obtain ⟨_, _, _, _, hN, hfin⟩ := chart_hypotheses f M hM hU
  have heq : (fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst ((f ⁻¹ᵁ U).toScheme ↘
          Spec (.of Γ(S, U))) (Spec.map (CommRingCat.ofHom
            (algebraMap Γ(S, U) q.asIdeal.ResidueField))))).obj (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
    funext q
    rw [← fiberCohomologyFinrank_chart f hU M n q]
    exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ q n
  rw [heq]
  exact upperSemicontinuous_finrank_cohomology_fiber _ hN hfin n

include hM in
/-- **The semicontinuity theorem over a locally Noetherian base.** Let `f : X ⟶ S` be a proper
flat morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X` with stalks flat over
the local rings of `X`, such as a locally free sheaf of finite rank. Then for every `n`, the
dimension `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` of the cohomology of `M` on the fibres of `f` is an upper
semicontinuous function on `S`. -/
theorem upperSemicontinuous_fiberCohomologyFinrank (n : ℕ) :
    UpperSemicontinuous (Scheme.Modules.fiberCohomologyFinrank M f n) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  refine fun r ↦ isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  -- Near `s`, compare with the affine open `U ≅ Spec Γ(S, U)` containing it.
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  obtain ⟨q, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have ho := upperSemicontinuous_iff_isOpen_preimage.mp
    (upperSemicontinuous_fiberCohomologyFinrank_fromSpec f M hM hU n) r
  refine ⟨hU.fromSpec '' _, ?_, hU.fromSpec.isOpenEmbedding.isOpenMap _ ho, q, hs, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hq'

include hM in
/-- Over an affine open `U` of `S`, the Euler characteristic of the fibres of `M` is locally
constant on `Spec Γ(S, U) ≅ U`, provided the fibre cohomology vanishes in degrees `≥ n`. -/
private lemma isLocallyConstant_eulerCharBelow_fiber_fromSpec {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (hn : ∀ (s : S) (m : ℕ), n ≤ m →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) m)) :
    IsLocallyConstant fun q : Spec (.of Γ(S, U)) ↦
      ∑ i ∈ Finset.range n, (-1) ^ i *
        (Scheme.Modules.fiberCohomologyFinrank M f i (hU.fromSpec q) : ℤ) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨chart f hU⟩
  obtain ⟨_, _, _, _, hN, hfin⟩ := chart_hypotheses f M hM hU
  have hn' (q : PrimeSpectrum Γ(S, U)) (m : ℕ) (hm : n ≤ m) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst ((f ⁻¹ᵁ U).toScheme ↘
          Spec (.of Γ(S, U))) (Spec.map (CommRingCat.ofHom
            (algebraMap Γ(S, U) q.asIdeal.ResidueField))))).obj (M.restrict (f ⁻¹ᵁ U).ι)) m) :=
    (Scheme.Modules.subsingleton_cohomology_fiber_iff_cohomology_pullback _ q m).mp
      ((subsingleton_cohomology_fiber_chart f hU M m q).mpr (hn _ m hm))
  have heq : (fun q : Spec (.of Γ(S, U)) ↦ ∑ i ∈ Finset.range n, (-1) ^ i *
      (Scheme.Modules.fiberCohomologyFinrank M f i (hU.fromSpec q) : ℤ)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Scheme.Modules.eulerCharBelow q.asIdeal.ResidueField
        (pullback ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) q.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) q.asIdeal.ResidueField))))).obj
            (M.restrict (f ⁻¹ᵁ U).ι)) n := by
    funext q
    rw [Scheme.Modules.eulerCharBelow_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← fiberCohomologyFinrank_chart f hU M i q]
    congr 2
    exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ q i
  rw [heq]
  exact TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber _ hN hfin n hn'

include hM in
/-- **Local constancy of the Euler characteristic over a locally Noetherian base.** Let
`f : X ⟶ S` be a proper flat morphism to a locally Noetherian scheme and `M` a coherent sheaf on
`X` with stalks flat over the local rings of `X`, such as a locally free sheaf of finite rank. If
the cohomology of `M` on every fibre of `f` vanishes in degrees `≥ n`, then the Euler
characteristic `s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` of the fibres is a
locally constant function on `S`. -/
theorem isLocallyConstant_eulerCharBelow_fiber (n : ℕ)
    (hn : ∀ (s : S) (m : ℕ), n ≤ m →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) m)) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      Scheme.Modules.eulerCharBelow (S.residueField s) (f.fiber s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n := by
  simp only [eulerCharBelow_fiber_eq_sum]
  refine (IsLocallyConstant.iff_exists_open _).mpr fun s ↦ ?_
  -- Near `s`, compare with the affine open `U ≅ Spec Γ(S, U)` containing it.
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  obtain ⟨q, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  obtain ⟨V, hV, hqV, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (isLocallyConstant_eulerCharBelow_fiber_fromSpec f M hM hU n hn) q
  refine ⟨hU.fromSpec '' V, hU.fromSpec.isOpenEmbedding.isOpenMap V hV, ⟨q, hqV, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hconst q' hq'

end Main

end AlgebraicGeometry.Scheme.Hom
