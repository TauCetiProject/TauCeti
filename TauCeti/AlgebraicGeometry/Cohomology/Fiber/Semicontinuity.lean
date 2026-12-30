/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Fibers.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Semicontinuity of fibre cohomology over a locally Noetherian base

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on
`X` that is flat over `S`: each stalk `M_x` is flat over the local ring `𝒪_{S, f x}`, acting
through the stalk map of `f`. This holds for instance when `f` is flat and `M` is locally free of
finite rank. Then for every `n` the function `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` on `S` is upper
semicontinuous (`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`). If
the cohomology of every fibre vanishes in degrees `≥ n`, the Euler characteristic
`s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` is locally constant on `S`
(`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`). Here
`X_s = X ×_S Spec κ(s)` is the scheme-theoretic fibre `f.fiber s`.

Over an affine base these are the semicontinuity theorem
`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber` and its Euler
characteristic companion `TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber`.
Both conclusions are local on `S`. Over an affine open `U ≅ Spec R` of `S`, the restriction of
`f` to `f⁻¹ U` is a base change of `f`
(`AlgebraicGeometry.IsAffineOpen.isPullback_morphismRestrict_isoSpec`), so its fibres are those of
`f` over the points of `U` (`CategoryTheory.IsPullback.fiberCohomologyFinrank_baseChange`); it is
proper over the Noetherian ring `R`. The restriction of `M` is flat over `R`, because `R ⟶ 𝒪_{S,s}`
is a localization and the stalks of the pullback are those of `M`
(`AlgebraicGeometry.Scheme.Modules.flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen`).
It has finitely generated cohomology
(`AlgebraicGeometry.Scheme.Hom.finite_cohomology_preimageOverAffineOpen`), and its fibres are the
concrete fibres of the affine statements
(`AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback`).
Semicontinuity then descends from the affine charts through
`AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank_iff_openCover`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_eq_zero_iff`: for a proper morphism, the
  finrank of the cohomology of a coherent sheaf on a fibre is zero exactly when it vanishes;
* `AlgebraicGeometry.Scheme.Hom.upperSemicontinuous_fiberCohomologyFinrank`: the semicontinuity
  theorem over a locally Noetherian base;
* `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_eulerCharBelow_fiber`: local constancy of the
  Euler characteristic of the fibres over a locally Noetherian base;
* `AlgebraicGeometry.Scheme.Hom.exists_isLocallyConstant_lineBundleClass_eulerCharBelow_fiber`: for
  a proper flat morphism to a Noetherian scheme, the Euler characteristics of the restrictions of
  every line-bundle class to the fibres are locally constant, truncated below any `n` beyond a
  bound that does not depend on the class.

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

/-- For a scheme `Y` over `Spec R` and a prime `q` of `R`, the projection to `Y` from the base
change of `Y` to the residue field `κ(q)`: the concrete fibre of the affine semicontinuity
theorems. -/
private abbrev primeFiberι {R : Type u} [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    (q : PrimeSpectrum R) :
    pullback (Y ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ⟶ Y :=
  pullback.fst _ _

variable {X S : Scheme.{u}} (f : X ⟶ S)


/-- The truncated Euler characteristic of `M` on the fibre of `f` at `s` is the alternating sum of
the fibre cohomology finranks. -/
private lemma eulerCharBelow_fiber_eq_sum (M : X.Modules) (n : ℕ) (s : S) :
    letI := f.fiberOverSpecResidueField s
    Scheme.Modules.eulerCharBelow (S.residueField s) (f.fiber s)
        ((Scheme.Modules.pullback (f.fiberι s)).obj M) n =
      ∑ i ∈ Finset.range n, (-1) ^ i * (Scheme.Modules.fiberCohomologyFinrank M f i s : ℤ) := by
  simp only [Scheme.Modules.eulerCharBelow_def, Scheme.Modules.fiberCohomologyFinrank_def]

/-- For `f` proper and `M` coherent, the cohomology of `M` on a fibre of `f` has finrank zero if and
only if it vanishes. -/
theorem fiberCohomologyFinrank_eq_zero_iff [IsProper f] (M : X.Modules) [M.IsFinitePresentation]
    (n : ℕ) (s : S) :
    Scheme.Modules.fiberCohomologyFinrank M f n s = 0 ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by
  let := f.fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (.of (S.residueField s))) :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  have := Scheme.Modules.finite_cohomology_of_isProper (S.residueField s)
    ((Scheme.Modules.pullback (f.fiberι s)).obj M) n
  rw [Scheme.Modules.fiberCohomologyFinrank_def]
  exact Module.finrank_zero_iff

section Main

variable [IsProper f] [IsLocallyNoetherian S] (M : X.Modules) [M.IsFinitePresentation]
  (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

include hM in
/-- Over an affine open `U` of `S`, the fibre cohomology finranks of `M` are upper semicontinuous
on `Spec Γ(S, U) ≅ U`. -/
private lemma upperSemicontinuous_fiberCohomologyFinrank_fromSpec {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ) :
    UpperSemicontinuous fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ hM x
  have heq : (fun q : Spec (.of Γ(S, U)) ↦
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
          ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) n) := by
    funext q
    exact f.fiberCohomologyFinrank_eq_finrank_cohomology_pullback_preimageOverAffineOpen hU M n q
  rw [heq]
  exact upperSemicontinuous_finrank_cohomology_fiber _ hN hfin n

include hM in
/-- **The semicontinuity theorem over a locally Noetherian base.** Let `f : X ⟶ S` be a proper
morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`, in
that each stalk `M_x` is flat over `𝒪_{S, f x}`; for instance `f` flat and `M` locally free of
finite rank. Then for every `n`, the dimension `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` of the cohomology of
`M` on the fibres of `f` is an upper semicontinuous function on `S`. -/
theorem upperSemicontinuous_fiberCohomologyFinrank (n : ℕ) :
    UpperSemicontinuous (Scheme.Modules.fiberCohomologyFinrank M f n) := by
  refine (upperSemicontinuous_fiberCohomologyFinrank_iff_openCover f M S.directedAffineCover
    n).mpr fun ⟨U, hU⟩ ↦ ?_
  have hU : IsAffineOpen U := hU
  -- Over the affine open `U ≅ Spec Γ(S, U)`, the base change of `f` has the fibres of `f`.
  have h := (upperSemicontinuous_fiberCohomologyFinrank_fromSpec f M hM hU n).comp
    hU.isoSpec.hom.continuous
  have heq : (fun q ↦ Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q)) ∘
      hU.isoSpec.hom = Scheme.Modules.fiberCohomologyFinrank
        ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj M) (pullback.snd f U.ι) n := by
    funext s
    have hs : hU.fromSpec (hU.isoSpec.hom s) = U.ι s := by
      rw [← Scheme.Hom.comp_apply, hU.isoSpec_hom_fromSpec]
    exact (congrArg (Scheme.Modules.fiberCohomologyFinrank M f n) hs).trans
      ((IsPullback.of_hasPullback f U.ι).fiberCohomologyFinrank_baseChange M n s).symm
  exact (congrArg UpperSemicontinuous heq).mp h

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
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ hM x
  have hn' (q : PrimeSpectrum Γ(S, U)) (m : ℕ) (hm : n ≤ m) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
        ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) m) :=
    (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
      M hU m q.asIdeal).mp (hn _ m hm)
  have heq : (fun q : Spec (.of Γ(S, U)) ↦ ∑ i ∈ Finset.range n, (-1) ^ i *
      (Scheme.Modules.fiberCohomologyFinrank M f i (hU.fromSpec q) : ℤ)) =
      fun q : PrimeSpectrum Γ(S, U) ↦ Scheme.Modules.eulerCharBelow q.asIdeal.ResidueField _
        ((Scheme.Modules.pullback (primeFiberι (f ⁻¹ᵁ U).toScheme q)).obj
          ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) n := by
    funext q
    rw [Scheme.Modules.eulerCharBelow_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [f.fiberCohomologyFinrank_eq_finrank_cohomology_pullback_preimageOverAffineOpen hU M i q]
  rw [heq]
  exact TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber _ hN hfin n hn'

include hM in
/-- **Local constancy of the Euler characteristic over a locally Noetherian base.** Let
`f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on `X`
that is flat over `S`, in that each stalk `M_x` is flat over `𝒪_{S, f x}`; for instance `f` flat
and `M` locally free of finite rank. If the cohomology of `M` on every fibre of `f` vanishes in
degrees `≥ n`, then the Euler characteristic
`s ↦ χ(X_s, M_s) = ∑_{i < n} (-1)ⁱ dim_{κ(s)} Hⁱ(X_s, M_s)` of the fibres is a locally constant
function on `S`. -/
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

/-- **Euler characteristics of line bundles on the fibres of a proper flat family.** Let `f : X ⟶ S`
be a proper flat morphism to a Noetherian scheme. There is a bound `b`, depending only on `X`, such
that for every `n ≥ b` and every line-bundle class `a` on `X` the Euler characteristic of the
restriction of `a` to the fibre `X_s`, truncated below `n`, is a locally constant function of
`s`. -/
theorem exists_isLocallyConstant_lineBundleClass_eulerCharBelow_fiber [IsNoetherian S] [IsProper f]
    [Flat f] :
    ∃ b : ℕ, ∀ n, b ≤ n → ∀ a : LineBundleClass X, IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      LineBundleClass.eulerCharBelow (S.residueField s)
        (LineBundleClass.pullback (f.fiberι s) a) n := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_subsingleton_cohomology_of_isAffineHom X
  refine ⟨b, fun n hn a ↦ ?_⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj] using
    f.isLocallyConstant_eulerCharBelow_fiber L.obj (fun x ↦ L.obj.flat_stalk_over_target f x) n
      fun s m hm ↦ hb (f.fiberι s) _ m (hn.trans hm)

end AlgebraicGeometry.Scheme.Hom
