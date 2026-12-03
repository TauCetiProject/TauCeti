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
Cutting `g ∈ G_f` along `{w, w.conjPlace}` recovers `ι_w(g_w)`, so every `g ∈ G_f` factors as
`ι_w(g_w)` times its cut off `{w, w.conjPlace}`. For a representation `ρ` of `G_f` on an
`A`-module `W`, elements supported off `{w, w.conjPlace}` commute with `ι_w` and therefore fix any
`GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw` once they fix a generating set. When `A` is
noetherian and `ρ` is admissible, every finitely generated (in particular cyclic)
`GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw` is admissible.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.cut_pair_eq_ofSplitPlace`: cutting `g ∈ G_f` along
  `{w, w.conjPlace}` equals `ofSplitPlace E ι w hw (proj E ι w g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_proj_mul_cut_compl`: `g ∈ G_f` factors as
  `ofSplitPlace E ι w hw (proj E ι w g) * cut E ι {w, w.conjPlace}ᶜ _ g`.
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

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Cutting `g ∈ G_f` along `{w, w.conjPlace}` at a split place `w` recovers
`ofSplitPlace E ι w hw (proj E ι w g)`. -/
theorem cut_pair_eq_ofSplitPlace {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hS : conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace})
    (g : finiteAdelicUnitaryGroup E ι) :
    cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) hS g =
      ofSplitPlace E ι w hw (proj E ι w g) := by
  refine ext_proj fun u ↦ ?_
  rcases eq_or_ne u w with rfl | hu
  · rw [proj_cut_of_mem hS g (Set.mem_insert u _), proj_ofSplitPlace_self]
  rcases eq_or_ne u w.conjPlace with rfl | hu'
  · rw [proj_cut_of_mem hS g (Set.mem_insert_of_mem _ rfl), proj_conjPlace_ofSplitPlace,
      proj_conjPlace]
  · rw [proj_cut_of_notMem hS g (by simp [hu, hu']), proj_ofSplitPlace_of_ne hw hu hu']

/-- Every element `g ∈ G_f` factors at a split place `w` as the product of its split-place
component `ofSplitPlace E ι w hw (proj E ι w g)` and its cut off `{w, w.conjPlace}`. -/
theorem ofSplitPlace_proj_mul_cut_compl {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hSc : conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (g : finiteAdelicUnitaryGroup E ι) :
    ofSplitPlace E ι w hw (proj E ι w g) *
        cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ hSc g = g := by
  have hS : conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) =
      {w, w.conjPlace} := by
    rw [← compl_compl ({w, w.conjPlace} : Set _), Set.preimage_compl, hSc]
  rw [← cut_pair_eq_ofSplitPlace hw hS g]
  exact cut_mul_cut_compl hS g

end TauCeti.finiteAdelicUnitaryGroup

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
    (hSc : conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    {S : Subrepresentation (ρ.atSplitPlace w hw)}
    {s : Set (ρ.atSplitPlace w hw).asModule}
    (hs : S.asSubmodule ≤ Submodule.span A[GL (Fin n) (w.adicCompletion E)] s)
    {U : Subgroup (GL (Fin n) (w.adicCompletion E))}
    {K_off K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hKoff_s : ∀ v ∈ s, ∀ k ∈ K_off, ρ k v = v)
    (hKU : K ≤ U.comap (proj E (Fin n) w))
    (hKoff : K ≤ K_off.comap (cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ hSc)) :
    S.toSubmodule ⊓ invariants ((ρ.atSplitPlace w hw).comp U.subtype) ≤
      invariants (ρ.comp K.subtype) := by
  intro y hy
  obtain ⟨hy_S, hy_U⟩ := Submodule.mem_inf.mp hy
  rw [mem_invariants] at hy_U ⊢
  intro k
  have hk_supp : cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ hSc k ∈
      supportedOn E (Fin n) ({w, w.conjPlace} : Set _)ᶜ := by
    rw [← range_cut (hS := hSc)]
    exact ⟨k, rfl⟩
  have hk_y : ρ (cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ hSc k) y = y :=
    apply_eq_self_of_mem_subrepresentation_atSplitPlace hw hk_supp hs
      (fun v hv ↦ hKoff_s v hv _ (hKoff k.property)) hy_S
  have hk_w : ρ (ofSplitPlace E (Fin n) w hw (proj E (Fin n) w k)) y = y := by
    simpa [MonoidHom.comp_apply, atSplitPlace_apply] using
      hy_U ⟨proj E (Fin n) w k, hKU k.property⟩
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← ofSplitPlace_proj_mul_cut_compl hw hSc k.val,
    map_mul, mul_apply_eq_comp, hk_y, hk_w]

/-- Over a noetherian commutative ring, if `ρ` is an admissible representation of `G_f`, then every
finitely generated `GL_n(E_w)`-subrepresentation of `ρ.atSplitPlace w hw` is admissible. -/
theorem isAdmissible_of_fg_atSplitPlace [IsNoetherianRing A] [IsAdmissible ρ]
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {S : Subrepresentation (ρ.atSplitPlace w hw)} (hS : S.asSubmodule.FG) :
    IsAdmissible S.toRepresentation := by
  obtain ⟨s, hs⟩ := hS
  have hSc : conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Function.Involutive.eq_iff conjPlace_conjPlace,
      (Function.Involutive.injective conjPlace_conjPlace).eq_iff, or_comm]
  let cutOff := cut E (Fin n) ({w, w.conjPlace} : Set _)ᶜ hSc
  let stab (v : (ρ.atSplitPlace w hw).asModule) :
      OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    ⟨ρ.stabilizer (v : W), (IsAdmissible.toIsSmooth (ρ := ρ)).isOpen_stabilizer _⟩
  let K_off := s.inf stab
  let K₀ : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    ⟨integralAdelicUnitaryGroup E (Fin n), isOpen_integralAdelicUnitaryGroup E (Fin n)⟩
  refine ⟨fun U hU ↦ ?_⟩
  let K : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
    U.comap (proj E (Fin n) w) (continuous_proj w) ⊓
      K_off.comap cutOff (continuous_cut _ hSc) ⊓ K₀.comap cutOff (continuous_cut _ hSc)
  have hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
    ((hU.image (continuous_ofSplitPlace hw)).mul
      (isCompact_integralAdelicUnitaryGroup E (Fin n))).of_isClosed_subset K.isClosed fun k hk ↦
      ⟨_, ⟨proj E (Fin n) w k, hk.left.left, rfl⟩, cutOff k, hk.right,
        ofSplitPlace_proj_mul_cut_compl hw hSc k⟩
  have hK_fin := IsAdmissible.finite_invariants (ρ := ρ) K hK_compact
  have hle : S.toSubmodule ⊓ invariants ((ρ.atSplitPlace w hw).comp (U : Subgroup _).subtype) ≤
      invariants (ρ.comp (K : Subgroup _).subtype) :=
    invariants_subrepresentation_atSplitPlace_le hw hSc hs.ge (K_off := K_off.toSubgroup)
      (fun v hv _ hk ↦ mem_stabilizer.mp (le_iff_mem_imp_mem.mp (Finset.inf_le (f := stab) hv) hk))
      (fun _ hk ↦ hk.left.left) (fun _ hk ↦ hk.left.right)
  let f : invariants (S.toRepresentation.comp (U : Subgroup _).subtype) →ₗ[A]
      invariants (ρ.comp (K : Subgroup _).subtype) :=
    { toFun := fun y ↦ ⟨y.val.val, hle (Submodule.mem_inf.mpr ⟨y.val.property, by
        rw [mem_invariants]
        intro u
        have hy := y.property
        rw [mem_invariants] at hy
        exact congrArg Subtype.val (hy u)⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective f fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val hxy))

/-- Over a noetherian commutative ring, if `ρ` is an admissible representation of `G_f`, then the
`GL_n(E_w)`-cyclic subrepresentation generated by any vector `v : W` is admissible. -/
instance instIsAdmissibleCyclicSubrepresentationAtSplitPlace [IsNoetherianRing A]
    [IsAdmissible ρ] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (v : W) :
    IsAdmissible ((ρ.atSplitPlace w hw).cyclicSubrepresentation v).toRepresentation :=
  isAdmissible_of_fg_atSplitPlace hw
    (by rw [asSubmodule_cyclicSubrepresentation]; exact Submodule.fg_span_singleton _)

end Representation
