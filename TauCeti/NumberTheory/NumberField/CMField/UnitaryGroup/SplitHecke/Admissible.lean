/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.RepresentationTheory.Invariants

/-!
# Admissibility of local finitely generated subrepresentations at a split place

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), and `w` a split finite place (`hw : w.conjPlace ≠ w`).
For a representation `ρ` of `G_f` on an `A`-module `W`, elements supported off `{w, w.conjPlace}`
commute with `ι_w` and therefore fix any `GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw`
once they fix a generating set. Combining this with the split-place factorization
`ofSplitPlace_proj_mul_cut_compl`, when `A` is noetherian and `ρ` is admissible, every finitely
generated (in particular cyclic) `GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw` is
admissible.

## Main results

* `Representation.apply_eq_self_of_mem_subrepresentation_atSplitPlace`: an element of `G_f`
  supported off `{w, w.conjPlace}` fixing a generating set of `S` fixes all of `S`.
* `Representation.invariants_subrepresentation_atSplitPlace_le`: `U`-invariants in `S` lie in
  `K`-invariants whenever `K` projects into `U` at `w` and fixes a generating set off
  `{w, w.conjPlace}`.
* `Representation.isAdmissible_of_fg_atSplitPlace`,
  `Representation.instIsAdmissibleCyclicSubrepresentationAtSplitPlace`: over a noetherian ring,
  finitely generated and cyclic `GL_n(E_w)`-subrepresentations of `ρ.atSplitPlace w hw` are
  admissible when `ρ` is admissible.

## Provenance

Adapted and generalized (from finite-dimensionality of pro-`p` Iwahori invariants in the
`GL_n(E_w)`-cyclic span of an algebraic modular form over `ℂ`) from the `Module.Finite` instance on
`(cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf (levelSpace (localFormRep V κ hw).ρ proIwahori)`
in `grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise MonoidAlgebra

namespace Representation

variable {E A W : Type*} [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] {n : ℕ}
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}

/-- Any element of `G_f` supported off `{w, w.conjPlace}` that fixes every vector in a generating
set of a `GL_n(E_w)`-subrepresentation `S` fixes every vector in `S`. -/
theorem apply_eq_self_of_mem_subrepresentation_atSplitPlace
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    {S : Subrepresentation (ρ.atSplitPlace w hw)}
    {s : Set (ρ.atSplitPlace w hw).asModule}
    (hs : S.asSubmodule ≤ Submodule.span A[GL (Fin n) (w.adicCompletion E)] s)
    (hks : ∀ v ∈ s, ρ k v = v) {y : W} (hy : y ∈ S) : ρ k y = y := by
  let E_k : Subrepresentation (ρ.atSplitPlace w hw) :=
    { toSubmodule := LinearMap.eqLocus (ρ k) LinearMap.id
      apply_mem_toSubmodule := fun g x hx ↦ by
        simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, atSplitPlace_apply] at hx ⊢
        rw [apply_ofSplitPlace_comm hw hk g x, hx] }
  have hle : S.asSubmodule ≤ E_k.asSubmodule :=
    hs.trans (Submodule.span_le.mpr fun v hv ↦
      Subrepresentation.mem_asSubmodule_iff.mpr (LinearMap.mem_eqLocus.mpr (hks v hv)))
  have hyE : y ∈ E_k :=
    Subrepresentation.mem_asSubmodule_iff.mp
      (hle (Subrepresentation.mem_asSubmodule_iff (v := y).mpr hy))
  exact LinearMap.mem_eqLocus.mp hyE

/-- If `K_off` fixes a generating set of a `GL_n(E_w)`-subrepresentation `S` and `K ≤ G_f` has
`w`-component in `U` and off-`{w, w.conjPlace}` cut in `K_off`, then every `U`-invariant vector in
`S` is `K`-invariant. -/
theorem invariants_subrepresentation_atSplitPlace_le
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {S : Subrepresentation (ρ.atSplitPlace w hw)}
    {s : Set (ρ.atSplitPlace w hw).asModule}
    (hs : S.asSubmodule ≤ Submodule.span A[GL (Fin n) (w.adicCompletion E)] s)
    {U : Subgroup (GL (Fin n) (w.adicCompletion E))}
    {K_off K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hKoff_s : ∀ v ∈ s, ∀ k ∈ K_off, ρ k v = v)
    (hKU : K ≤ U.comap (proj E (Fin n) w))
    (hKoff : K ≤ K_off.comap
      (cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ (preimage_conjPlace_compl_pair w))) :
    S.toSubmodule ⊓ invariants ((ρ.atSplitPlace w hw).comp U.subtype) ≤
      invariants (ρ.comp K.subtype) := by
  intro y hy
  obtain ⟨hy_S, hy_U⟩ := Submodule.mem_inf.mp hy
  rw [mem_invariants] at hy_U ⊢
  intro k
  have hk_y :
      ρ (cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ (preimage_conjPlace_compl_pair w) k) y = y :=
    apply_eq_self_of_mem_subrepresentation_atSplitPlace hw
      (cut_mem_supportedOn (preimage_conjPlace_compl_pair w) k) hs
      (fun v hv ↦ hKoff_s v hv _ (hKoff k.property)) hy_S
  have hk_w : ρ (ofSplitPlace E (Fin n) w hw (proj E (Fin n) w k)) y = y := by
    simpa [MonoidHom.comp_apply, atSplitPlace_apply] using
      hy_U ⟨proj E (Fin n) w k, hKU k.property⟩
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← ofSplitPlace_proj_mul_cut_compl hw k.val,
    map_mul, mul_apply_eq_comp, hk_y, hk_w]

/-- Over a noetherian commutative ring, if `ρ` is an admissible representation of `G_f`, then every
finitely generated `GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw` is admissible. -/
theorem isAdmissible_of_fg_atSplitPlace [IsNoetherianRing A] [IsAdmissible ρ]
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {S : Subrepresentation (ρ.atSplitPlace w hw)} (hS : S.asSubmodule.FG) :
    IsAdmissible S.toRepresentation := by
  obtain ⟨s, hs⟩ := hS
  let cutOff := cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ (preimage_conjPlace_compl_pair w)
  let stab (v : (ρ.atSplitPlace w hw).asModule) :
      OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    ⟨ρ.stabilizer (v : W), (IsAdmissible.toIsSmooth (ρ := ρ)).isOpen_stabilizer _⟩
  let K_off := s.inf stab
  let K₀ : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    ⟨integralAdelicUnitaryGroup E (Fin n), isOpen_integralAdelicUnitaryGroup E (Fin n)⟩
  refine ⟨fun U hU ↦ ?_⟩
  let K : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    U.comap (proj E (Fin n) w) (continuous_proj w) ⊓
      K_off.comap cutOff (continuous_cut _ (preimage_conjPlace_compl_pair w)) ⊓
      K₀.comap cutOff (continuous_cut _ (preimage_conjPlace_compl_pair w))
  have hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
    ((hU.image (continuous_ofSplitPlace hw)).mul
      (isCompact_integralAdelicUnitaryGroup E (Fin n))).of_isClosed_subset K.isClosed fun k hk ↦
      ⟨_, ⟨proj E (Fin n) w k, hk.left.left, rfl⟩, cutOff k, hk.right,
        ofSplitPlace_proj_mul_cut_compl hw k⟩
  have hK_fin := IsAdmissible.finite_invariants (ρ := ρ) K hK_compact
  have hle : S.toSubmodule ⊓ invariants ((ρ.atSplitPlace w hw).comp (U : Subgroup _).subtype) ≤
      invariants (ρ.comp (K : Subgroup _).subtype) :=
    invariants_subrepresentation_atSplitPlace_le hw hs.ge (K_off := K_off.toSubgroup)
      (fun v hv _ hk ↦ mem_stabilizer.mp (le_iff_mem_imp_mem.mp (Finset.inf_le (f := stab) hv) hk))
      (fun _ hk ↦ hk.left.left) (fun _ hk ↦ hk.left.right)
  have hsub : (invariants (S.toRepresentation.comp (U : Subgroup _).subtype)).map
        S.toSubmodule.subtype ≤ invariants (ρ.comp (K : Subgroup _).subtype) := by
    rw [map_subtype_invariants_toRepresentation_comp, inf_comm]
    exact hle
  let e := Submodule.equivMapOfInjective S.toSubmodule.subtype S.toSubmodule.injective_subtype
    (invariants (S.toRepresentation.comp (U : Subgroup _).subtype))
  exact Module.Finite.of_injective
    ((Submodule.inclusion hsub).comp e.toLinearMap)
    ((Submodule.inclusion_injective hsub).comp e.injective)

/-- Over a noetherian commutative ring, if `ρ` is an admissible representation of `G_f`, then the
`GL_n(E_w)`-cyclic subrepresentation generated by any vector `v : W` is admissible. -/
instance instIsAdmissibleCyclicSubrepresentationAtSplitPlace [IsNoetherianRing A]
    [IsAdmissible ρ] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (v : W) :
    IsAdmissible ((ρ.atSplitPlace w hw).cyclicSubrepresentation v).toRepresentation :=
  isAdmissible_of_fg_atSplitPlace hw
    (by rw [asSubmodule_cyclicSubrepresentation]; exact Submodule.fg_span_singleton _)

end Representation
