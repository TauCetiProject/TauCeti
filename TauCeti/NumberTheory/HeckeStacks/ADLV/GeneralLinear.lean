/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.Points
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Lattices without modification over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. For
`b ∈ GL_n(Breve E)`, the point locus for `w = 1` and the level `GL_n(𝒪[Breve E])` is the set of
`𝒪[Breve E]`-lattices `Λ` in `Breve E ^ n` with `b σ(Λ) = Λ`. It is the set of points of the moduli
space of local shtukas for `GL_n` without legs.

By Lang's theorem for `GL_n` over the complete local ring `𝒪[Breve E]`, every element of
`GL_n(𝒪[Breve E])` is of the form `x⁻¹ σ(x)`. So the locus is empty unless `b` is `σ`-conjugate to
`1`, and in particular when `det b` is not a unit; the `σ`-centralizer of `b` acts transitively on
it; and for `b = 1` it is `GL_n(E) ⧸ GL_n(𝒪[E])`, the set of `𝒪[E]`-lattices in `E ^ n`. This holds
in both characteristics.

## Main definitions

* `TauCeti.ADLV.quotientIntegralGLEquiv`: the bijection of `GL_n(E) ⧸ GL_n(𝒪[E])` with the locus for
  `b = w = 1`.

## Main results

* `TauCeti.ADLV.surjOn_inv_mul_map_frobenius_integralGL`: Lang's theorem for `GL_n(𝒪[Breve E])`.
* `TauCeti.ADLV.nonempty_affineDeligneLusztigPoints_integralGL_one_iff`: the locus is nonempty
  exactly when `b` is `σ`-conjugate to `1`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_integralGL_one_eq_empty`: the locus is empty when
  `det b` is not a unit.
* `TauCeti.ADLV.isPretransitive_affineDeligneLusztigSubMulAction_integralGL_one`: the
  `σ`-centralizer of `b` acts transitively on the locus.

## References

* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 23.2.1, for shtukas without legs.
-/

public section

open HeckeRing.GLn Matrix MonoidHom TauCeti.MaxUnramifiedCompletion ValuativeRel
open scoped MatrixGroups

namespace TauCeti.ADLV

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. -/
local notation "Φ" => GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E)
/-- The level `GL_n(𝒪[Breve E])`. -/
local notation "K₀" => integralGL 𝒪[Breve E] (Breve E) ι

variable (E ι) in
/-- The inclusion `GL_n(𝒪[Breve E]) → GL_n(Breve E)` commutes with the arithmetic Frobenius. -/
theorem map_frobenius_map_algebraMap (g : GL ι 𝒪[Breve E]) :
    Φ (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)) g) =
      GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))
        (GeneralLinearGroup.map (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) g) := by
  ext i j
  simp [Algebra.algebraMap_ofSubsemiring_apply]

variable (E ι) in
/-- The arithmetic Frobenius maps `GL_n(𝒪[Breve E])` into itself. -/
theorem mapsTo_map_frobenius_integralGL : Set.MapsTo Φ K₀ K₀ := by
  rintro _ ⟨g, rfl⟩
  exact ⟨_, (map_frobenius_map_algebraMap E ι g).symm⟩

variable (E ι) in
/-- **Lang's theorem for `GL_n(𝒪[Breve E])`.** Every element of `GL_n(𝒪[Breve E])` is of the form
`x⁻¹ * σ x` with `x ∈ GL_n(𝒪[Breve E])`, for the arithmetic Frobenius `σ`. -/
theorem surjOn_inv_mul_map_frobenius_integralGL :
    Set.SurjOn (fun x ↦ x⁻¹ * Φ x) (K₀ : Set (GL ι (Breve E))) K₀ := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, -, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  exact surjOn_inv_mul_map_range Φ _ _ (map_frobenius_map_algebraMap E ι)
    (IsLocalRing.surjective_commutatorMap_generalLinearGroup_map ι (IsNoetherian.noetherian _)
      hf hφ)

/-- The locus for `b`, `w = 1` and the level `GL_n(𝒪[Breve E])` is nonempty exactly when `b` is
`σ`-conjugate to `1` in `GL_n(Breve E)`. -/
theorem nonempty_affineDeligneLusztigPoints_integralGL_one_iff {b : GL ι (Breve E)} :
    (affineDeligneLusztigPoints Φ K₀ b 1).Nonempty ↔
      TwistedConjClasses.mk Φ b = TwistedConjClasses.mk Φ 1 :=
  nonempty_affineDeligneLusztigPoints_one_iff (surjOn_inv_mul_map_frobenius_integralGL E ι)

/-- The locus for `b`, `w = 1` and the level `GL_n(𝒪[Breve E])` is empty when the determinant of `b`
is not a unit of `𝒪[Breve E]`. -/
theorem affineDeligneLusztigPoints_integralGL_one_eq_empty {b : GL ι (Breve E)}
    (hb : valuation (Breve E) (b : Matrix ι ι (Breve E)).det ≠ 1) :
    affineDeligneLusztigPoints Φ K₀ b 1 = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_affineDeligneLusztigPoints_integralGL_one_iff,
    TwistedConjClasses.mk_eq_mk_iff]
  rintro ⟨x, rfl⟩
  -- the determinant is `det x / σ(det x)`, and `σ` preserves the valuation
  refine hb ?_
  have hx : valuation (Breve E) (x : Matrix ι ι (Breve E)).det ≠ 0 := by
    simpa using (GeneralLinearGroup.det x).ne_zero
  rw [← GeneralLinearGroup.val_det_apply, mul_one, map_mul, map_inv, GeneralLinearGroup.map_det]
  simp [frobenius_valuation_eq, hx]

/-- The `σ`-centralizer of `b` acts transitively on the locus for `b`, `w = 1` and the level
`GL_n(𝒪[Breve E])`. -/
theorem isPretransitive_affineDeligneLusztigSubMulAction_integralGL_one (b : GL ι (Breve E)) :
    MulAction.IsPretransitive (@MulAction.stabilizer _ _ _ (MonoidHom.twistedConjAction Φ) b)
      (affineDeligneLusztigSubMulAction Φ K₀ b 1) :=
  isPretransitive_affineDeligneLusztigSubMulAction_one
    (surjOn_inv_mul_map_frobenius_integralGL E ι) b

variable (E ι) in
/-- **The locus for `b = w = 1`** and the level `GL_n(𝒪[Breve E])` is `GL_n(E) ⧸ GL_n(𝒪[E])`: a
lattice in `Breve E ^ n` stable under the Frobenius comes from a unique lattice in `E ^ n`. -/
noncomputable def quotientIntegralGLEquiv :
    GL ι E ⧸ integralGL 𝒪[E] E ι ≃ affineDeligneLusztigPoints Φ K₀ 1 1 :=
  (Subgroup.quotientEquivOfEq (comap_range_map_algebraMap_integer E ι).symm).trans
    (quotientComapEquiv (fixedSubgroup_map_frobenius E ι).symm
      (surjOn_inv_mul_map_frobenius_integralGL E ι))

/-- The bijection sends the coset of `g ∈ GL_n(E)` to the coset of `g` in `GL_n(Breve E)`. -/
@[simp]
theorem coe_quotientIntegralGLEquiv_mk (g : GL ι E) :
    (quotientIntegralGLEquiv E ι g : GL ι (Breve E) ⧸ K₀) =
      (GeneralLinearGroup.map (algebraMap E (Breve E)) g : GL ι (Breve E)) :=
  coe_quotientComapEquiv_mk _ _ g

end TauCeti.ADLV
