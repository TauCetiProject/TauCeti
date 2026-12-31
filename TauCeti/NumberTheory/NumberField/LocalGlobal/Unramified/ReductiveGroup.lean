/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
public import TauCeti.NumberTheory.LocalField.Unramified.ReductiveGroup
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Embedding

/-!
# Quasi-split groups over a number field are unramified at almost all places

Let `G` be an affine group of finite type over a number field `K`. Over a finite extension `E` of
`K` it has a split maximal torus. At a finite place `v` of `K` which is unramified in `E`, the field
`E` embeds in a finite unramified extension of the completion `K_v`, so `G_{K_v}` has a split
maximal torus over that extension. Hence `G_{K_v}` splits over an unramified extension for all but
finitely many `v`.

A Borel subgroup of `G` over `K` gives one of `G_{K_v}` for every `v`. So a quasi-split reductive
group over `K`, for example a torus, is unramified at all but finitely many places.

## Main results

* `TauCeti.SplitMaximalTorus.splitsOverUnramified_adicCompletion`: a group which splits over `E`
  splits over an unramified extension of `K_v` for every `v` outside the ramified support of `E/K`.
* `TauCeti.FiniteTypeCommHopfAlgCat.eventually_splitsOverUnramified_adicCompletion`: an affine
  group of finite type over `K` splits over an unramified extension of `K_v` for almost all `v`.
* `TauCeti.reductiveCommHopfAlgProperty.eventually_isUnramifiedReductive_adicCompletion`: a
  quasi-split reductive group over `K` is unramified at almost all places.
* `TauCeti.torusCommHopfAlgProperty.eventually_isUnramified_adicCompletion`: a torus over `K` is
  unramified at almost all places.

## References

* J. Arthur, *An introduction to the trace formula* (2005), §16.
-/

public section

open CategoryTheory IsDedekindDomain NumberField

namespace TauCeti

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- **A group splitting over `E` splits over an unramified extension at every place unramified in
`E`.** Let `E/K` be an extension of number fields and `v` a finite place of `K` outside its ramified
support. If the base change to `E` of an affine group of finite type over `K` has a split maximal
torus, then the base change to `K_v` has one over a finite unramified extension of `K_v`. -/
theorem SplitMaximalTorus.splitsOverUnramified_adicCompletion {E : Type u} [Field E]
    [NumberField E] [Algebra K E] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {r : ℕ}
    (T : SplitMaximalTorus E (CommHopfAlgCat.baseChange (K := E) H.obj) r)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ NumberField.ramifiedSupport K E) :
    (FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H).SplitsOverUnramified := by
  let Ω := AlgebraicClosure (v.adicCompletion K)
  let φ : E →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨M, hM⟩ := φ.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  -- Regard `M` as an extension of `E`; the two structures of a `K`-algebra on `M` agree.
  let _ : Algebra E M.val := (φ.toRingHom.codRestrict M.val.toSubring hM).toAlgebra
  have : IsScalarTower K E M.val := .of_algebraMap_eq fun x ↦ Subtype.ext (φ.commutes x).symm
  exact FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff.mpr
    ⟨M.val, inferInstance, M.le_maximalUnramifiedExtension, r, ⟨(T.baseChange M.val).comapOfIso
    (CommHopfAlgCat.baseChangeTowerIso (E := v.adicCompletion K) K M.val H.obj ≪≫
      (CommHopfAlgCat.baseChangeTowerIso (E := E) K M.val H.obj).symm)⟩⟩

/-- **An affine group over a number field splits over an unramified extension at almost all
places.** For all but finitely many finite places `v` of `K`, the base change to `K_v` of an affine
group of finite type over `K` has a split maximal torus over a finite unramified extension
of `K_v`. -/
theorem FiniteTypeCommHopfAlgCat.eventually_splitsOverUnramified_adicCompletion
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (baseChange (K := v.adicCompletion K) H).SplitsOverUnramified := by
  obtain ⟨E, _, r, ⟨T⟩⟩ :=
    SplitMaximalTorus.exists_finiteDimensional_nonempty_baseChange K H.obj
  have : NumberField E := .of_module_finite K E
  filter_upwards [(NumberField.ramifiedSupport K E).finite_toSet.compl_mem_cofinite] with v hv
  exact T.splitsOverUnramified_adicCompletion hv

/-- **A quasi-split reductive group over a number field is unramified at almost all places.** If a
reductive group over `K` has a Borel subgroup over `K`, then for all but finitely many finite places
`v` of `K` its base change to `K_v` is an unramified reductive group. -/
theorem reductiveCommHopfAlgProperty.eventually_isUnramifiedReductive_adicCompletion
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : reductiveCommHopfAlgProperty K H)
    {B : HopfIdeal K H.obj} (hB : HopfIdeal.IsBorel K H.obj B) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (FiniteTypeCommHopfAlgCat.baseChange
        (K := v.adicCompletion K) H).IsUnramifiedReductive := by
  filter_upwards [H.eventually_splitsOverUnramified_adicCompletion] with v hv
  exact ⟨hH.baseChange, ⟨_, (hB.isBorelOver.baseChange (v.adicCompletion K)).isBorel⟩, hv⟩

/-- **A torus over a number field is unramified at almost all places**: for all but finitely many
finite places `v` of `K`, its base change to `K_v` splits over a finite unramified extension
of `K_v`. -/
theorem torusCommHopfAlgProperty.eventually_isUnramified_adicCompletion
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : torusCommHopfAlgProperty K H) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      TorusCommHopfAlgCat.IsUnramified
        ⟨FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H, hH.baseChange _⟩ := by
  filter_upwards [H.eventually_splitsOverUnramified_adicCompletion] with v hv
  exact TorusCommHopfAlgCat.splitsOverUnramified_iff_isUnramified.mp hv

end TauCeti
