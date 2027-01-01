/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Parabolic
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Parabolic.Projection
import TauCeti.Algebra.Lie.OfAssociative

/-!
# The Harish-Chandra homomorphism of a graded Lie algebra

Let `𝔤` be a Lie algebra graded by `ℤ`, with `𝔪` its piece of degree zero, `𝔫` the sum of the pieces
of positive degree and `𝔫⁻` the sum of the pieces of negative degree. This file specializes the
relative Harish-Chandra homomorphism `TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom` to the
parabolic decomposition `𝔤 = 𝔫 ⊕ (𝔪 ⊕ 𝔫⁻)` of `TauCeti.Algebra.Lie.Graded.Parabolic`, as
`TauCeti.gradedCenterHom : Z(U(𝔤)) → Z(U(𝔪))`.

Suppose that the base ring has no additive torsion and that there is a grading element `h`,
with `⁅h, x⁆ = n x` for `x` of degree `n`. A central element `z` commutes with `h`, so it has no
component of negative degree, and `z` is congruent to its image in `U(𝔪)` modulo `𝔫 U(𝔤)`. Hence
a linear map from a `𝔤`-module to an `𝔪`-module which intertwines the actions of `𝔪` and factors
through the coinvariants of `𝔫` intertwines the action of `z` with that of its image. An example is
the restriction to the Levi subgroup of functions invariant under the unipotent radical, such as
constant terms of automorphic forms.

## Main definitions

* `TauCeti.gradedParabolicProjection` and `TauCeti.gradedCenterHom`: the Harish-Chandra projection
  `U(𝔤) → U(𝔪)` and the Harish-Chandra homomorphism `Z(U(𝔤)) → Z(U(𝔪))`.

## Main results

* `TauCeti.gradedParabolicProjection_map_incl`,
  `TauCeti.gradedParabolicProjection_ι_mul_of_mem_gradedNilradical` and
  `TauCeti.gradedParabolicProjection_mul_ι_of_mem_of_neg`: the projection is the identity on `U(𝔪)`
  and vanishes on `𝔫 U(𝔤)` and on `U(𝔤) 𝔫⁻`.
* `TauCeti.apply_map_incl_gradedCenterHom`: `z` is congruent to its image modulo `𝔫 U(𝔤)`.
* `TauCeti.map_centralAction_eq_gradedCenterHom`: the action of the centre on `𝔫`-coinvariants.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §7.4.
* W. Casselman and M. S. Osborne, *The `𝔫`-cohomology of representations with an infinitesimal
  character*, Compositio Math. 31 (1975).
-/

public section

namespace TauCeti

open _root_.LieAlgebra _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A free module over a ring without additive torsion has no additive torsion. -/
private theorem hasUniqueDiv_of_free (R M : Type*) [CommRing R] [HasUniqueDiv R] [AddCommGroup M]
    [Module R M] [Module.Free R M] : HasUniqueDiv M :=
  Function.Injective.hasUniqueDiv (Module.Free.chooseBasis R M).repr.toAddMonoidHom
    (Module.Free.chooseBasis R M).repr.injective

private theorem hasUniqueDiv_of_isCompl {R M : Type*} [CommRing R] [HasUniqueDiv R]
    [AddCommGroup M] [Module R M] {A B : Submodule R M} [Module.Free R A] [Module.Free R B]
    (h : IsCompl A B) : HasUniqueDiv M :=
  have : Module.Free R M := .of_equiv (Submodule.prodEquivOfIsCompl A B h)
  hasUniqueDiv_of_free R M

private theorem hasUniqueDiv_universalEnvelopingAlgebra (R L : Type*) [CommRing R] [HasUniqueDiv R]
    [LieRing L] [LieAlgebra R L] [Module.Free R L] :
    HasUniqueDiv (_root_.UniversalEnvelopingAlgebra R L) :=
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R L) := IsWellOrder.linearOrder WellOrderingRel
  have : Module.Free R (_root_.UniversalEnvelopingAlgebra R L) :=
    .of_basis (Module.Free.chooseBasis R L).pbwBasis
  hasUniqueDiv_of_free R _

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ℤ → Submodule R L)
  [GradedLieAlgebra ℒ]

local notation "U" => _root_.UniversalEnvelopingAlgebra R
local notation "ιᵤ" => _root_.UniversalEnvelopingAlgebra.ι R

/-- Every element of the Levi factor lifts to an element of the opposite parabolic subalgebra
which normalizes the nilradical, namely itself. -/
theorem exists_gradedLeviProj_eq (m : gradedLevi ℒ) :
    ∃ b : gradedOppositeParabolic ℒ, gradedLeviProj ℒ b = m ∧
      ∀ x ∈ gradedNilradical ℒ, ⁅(b : L), x⁆ ∈ gradedNilradical ℒ :=
  ⟨LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic m, gradedLeviProj_inclusion ℒ m,
    fun _ hx ↦ lie_mem_gradedNilradical m.property hx⟩

/-- The symbol map `𝔤 → 𝔪` of the parabolic decomposition is the identity on `𝔪`. -/
@[simp]
theorem parabolicSymbolMap_gradedLeviProj_coe (m : gradedLevi ℒ) :
    parabolicSymbolMap (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
      (m : L) = m :=
  (parabolicSymbolMap_coe _ _
    (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic m)).trans
      (gradedLeviProj_inclusion ℒ m)

/-- The symbol map `𝔤 → 𝔪` of the parabolic decomposition is `𝔪`-equivariant. -/
theorem parabolicSymbolMap_gradedLeviProj_lie (m : gradedLevi ℒ) (x : L) :
    parabolicSymbolMap (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
      ⁅(m : L), x⁆ = ⁅m, parabolicSymbolMap
        (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ) x⁆ := by
  have h := parabolicSymbolMap_lie (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
    (gradedLeviProj ℒ) (b := LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic m)
    (fun _ hx ↦ lie_mem_gradedNilradical m.property hx) x
  rwa [gradedLeviProj_inclusion] at h

variable [Module.Free R (gradedNilradical ℒ)] [Module.Free R (gradedOppositeParabolic ℒ)]

/-- **The Harish-Chandra projection of a graded Lie algebra** `U(𝔤) → U(𝔪)`, for `𝔤` graded by `ℤ`
with Levi factor `𝔪` of degree zero, nilradical `𝔫` of positive degrees and opposite nilradical
`𝔫⁻` of negative degrees: the projection along `𝔫 U(𝔤) + U(𝔤) 𝔫⁻`. -/
noncomputable def gradedParabolicProjection : U L →ₗ[R] U (gradedLevi ℒ) :=
  parabolicProjection (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)

/-- The Harish-Chandra projection of a graded Lie algebra is the projection attached to its
parabolic decomposition. -/
theorem gradedParabolicProjection_def :
    gradedParabolicProjection ℒ = parabolicProjection
      (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ) :=
  (rfl)

/-- The Harish-Chandra projection is the identity on `U(𝔪)`. -/
@[simp]
theorem gradedParabolicProjection_map_incl (u : U (gradedLevi ℒ)) :
    gradedParabolicProjection ℒ (map R (gradedLevi ℒ).incl u) = u := by
  have hq : (gradedLeviProj ℒ).comp
      (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic) = LieHom.id :=
    LieHom.ext (gradedLeviProj_inclusion ℒ)
  rw [gradedParabolicProjection_def, ← map_incl_comp_map_inclusion R
      (gradedLevi_le_gradedOppositeParabolic (ℒ := ℒ)), AlgHom.comp_apply,
    parabolicProjection_map_incl, ← AlgHom.comp_apply, ← map_comp, hq, map_id, AlgHom.id_apply]

/-- The Harish-Chandra projection vanishes on `𝔫 U(𝔤)`. -/
theorem gradedParabolicProjection_ι_mul_of_mem_gradedNilradical {x : L}
    (hx : x ∈ gradedNilradical ℒ) (u : U L) :
    gradedParabolicProjection ℒ (ιᵤ x * u) = 0 :=
  parabolicProjection_ι_mul_of_mem _ _ hx u

/-- The Harish-Chandra projection vanishes on `U(𝔤) 𝔫⁻`. -/
theorem gradedParabolicProjection_mul_ι_of_mem_of_neg {n : ℤ} {x : L} (hx : x ∈ ℒ n)
    (hn : n < 0) (u : U L) :
    gradedParabolicProjection ℒ (u * ιᵤ x) = 0 := by
  have hx0 : gradedLeviProj ℒ ⟨x, le_gradedOppositeParabolic hn.le hx⟩ = 0 :=
    Subtype.ext (by simp [DirectSum.decompose_of_mem_ne ℒ hx hn.ne])
  have h := parabolicProjection_mul_map_incl (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
    (gradedLeviProj ℒ) u (ιᵤ ⟨x, le_gradedOppositeParabolic hn.le hx⟩)
  rwa [map_ι, map_ι, LieSubalgebra.coe_incl, hx0, map_zero, mul_zero] at h

/-- **The Harish-Chandra homomorphism of a graded Lie algebra** `Z(U(𝔤)) → Z(U(𝔪))`, the restriction
of `TauCeti.gradedParabolicProjection` to the centres, without a `ρ`-shift. -/
noncomputable def gradedCenterHom :
    Subalgebra.center R (U L) →ₐ[R] Subalgebra.center R (U (gradedLevi ℒ)) :=
  parabolicCenterHom (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
    (exists_gradedLeviProj_eq ℒ)

/-- The Harish-Chandra homomorphism is the restriction of the Harish-Chandra projection. -/
@[simp]
theorem coe_gradedCenterHom (z : Subalgebra.center R (U L)) :
    (gradedCenterHom ℒ z : U (gradedLevi ℒ)) = gradedParabolicProjection ℒ z :=
  coe_parabolicCenterHom_apply _ _ _ z

/-- The Harish-Chandra homomorphism of a graded Lie algebra is the relative Harish-Chandra
homomorphism of its parabolic decomposition. -/
theorem gradedCenterHom_def :
    gradedCenterHom ℒ = parabolicCenterHom (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
      (gradedLeviProj ℒ) (exists_gradedLeviProj_eq ℒ) :=
  (rfl)

variable {ℒ} [HasUniqueDiv R] {h : L} (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : R) • x)

include hh

/-- An element of `U(𝔪 ⊕ 𝔫⁻)` which commutes with the grading element lies in `U(𝔪)`. -/
private theorem map_inclusion_gradedLeviProj (h' : gradedOppositeParabolic ℒ) (hh' : (h' : L) = h)
    {u : U (gradedOppositeParabolic ℒ)} (hu : ⁅ιᵤ h', u⁆ = 0) :
    map R (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic)
      (map R (gradedLeviProj ℒ) u) = u := by
  have := hasUniqueDiv_of_isCompl (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
  have := hasUniqueDiv_universalEnvelopingAlgebra R (gradedOppositeParabolic ℒ)
  refine AlgHom.apply_eq_self_of_lie_eq_zero (a := ιᵤ h')
    ((map R (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic)).comp
      (map R (gradedLeviProj ℒ)))
    (adjoin_range_ι R _) ?_ ?_ hu
  · rintro _ ⟨x, rfl⟩
    rw [AlgHom.comp_apply, map_ι, map_ι, ← LieHom.map_lie]
    have : ⁅h', LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic
        (gradedLeviProj ℒ x)⁆ = 0 := Subtype.ext <| by
      simpa [hh'] using (mem_gradedLevi_iff_lie_eq_zero hh).1 (gradedLeviProj ℒ x).property
    rw [this, map_zero]
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    rw [AlgHom.comp_apply, map_ι, map_ι, ← map_sub]
    -- it suffices to treat homogeneous elements of degree at most zero
    induction hx using gradedOppositeParabolic_induction with
    | mem n hn x hx =>
      rcases hn.eq_or_lt with rfl | hn'
      · have hx0 : LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic
            (gradedLeviProj ℒ ⟨x, le_gradedOppositeParabolic hn hx⟩) =
              ⟨x, le_gradedOppositeParabolic hn hx⟩ :=
          Subtype.ext (by simp [DirectSum.decompose_of_mem_same ℒ hx])
        rw [hx0, sub_self, map_zero]
        exact zero_mem _
      · have hx0 : gradedLeviProj ℒ ⟨x, le_gradedOppositeParabolic hn hx⟩ = 0 :=
          Subtype.ext (by simp [DirectSum.decompose_of_mem_ne ℒ hx hn'.ne])
        rw [hx0, map_zero, sub_zero]
        refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn' ?_)
        rw [Module.End.mem_eigenspace_iff, ad_apply, ← LieHom.map_lie, ← map_smul]
        exact congrArg _ (Subtype.ext (by simpa [hh'] using hh n x hx))
    | zero =>
      have h0 : (⟨0, zero_mem _⟩ : gradedOppositeParabolic ℒ) = 0 :=
        Subtype.ext (ZeroMemClass.coe_zero _).symm
      simp [h0]
    | add x y hx hy hx' hy' =>
      rw [← AddMemClass.mk_add_mk _ x y hx hy, map_add, map_add, add_sub_add_comm, map_add]
      exact add_mem hx' hy'

/-- **The defining congruence of the Harish-Chandra homomorphism**, `z ≡ μ(z)` modulo `𝔫 U(𝔤)`: a
linear map on `U(𝔤)` which vanishes on `𝔫 U(𝔤)` takes the same value at a central element `z` and at
its image in `U(𝔪)`. Here the grading of `𝔤` is given by the eigenvalues of `ad h`, over a ring
without additive torsion. -/
theorem apply_map_incl_gradedCenterHom {P : Type*} [AddCommMonoid P] [Module R P]
    (f : U L →ₗ[R] P) (hf : ∀ x ∈ gradedNilradical ℒ, ∀ u, f (ιᵤ x * u) = 0)
    (z : Subalgebra.center R (U L)) :
    f (map R (gradedLevi ℒ).incl (gradedCenterHom ℒ z)) = f z := by
  have hAB := isCompl_gradedNilradical_gradedOppositeParabolic ℒ
  rw [coe_gradedCenterHom, gradedParabolicProjection_def, ← map_parabolicProjection_id,
    ← apply_map_incl_parabolicProjection_id hAB f hf z, ← map_incl_comp_map_inclusion R
      (gradedLevi_le_gradedOppositeParabolic (ℒ := ℒ)), AlgHom.comp_apply]
  have := hasUniqueDiv_of_isCompl hAB
  have hm : h ∈ gradedLevi ℒ := (mem_gradedLevi_iff_lie_eq_zero hh).2 (lie_self h)
  let h' : gradedOppositeParabolic ℒ := ⟨h, gradedLevi_le_gradedOppositeParabolic hm⟩
  rw [map_inclusion_gradedLeviProj hh h' rfl]
  have h1 := parabolicProjection_ι_coe_mul hAB LieHom.id (b := h')
    (fun x hx ↦ lie_mem_gradedNilradical hm hx) z
  have h2 := parabolicProjection_mul_map_incl hAB LieHom.id (z : U L) (ιᵤ h')
  rw [map_ι, map_ι, LieSubalgebra.coe_incl, ← Subalgebra.mem_center_iff.1 z.property, h1] at h2
  rw [Ring.lie_def, sub_eq_zero]
  exact h2

/-- **The centre acts through the Harish-Chandra homomorphism on `𝔫`-coinvariants.** Let
`𝔤` be graded by the eigenvalues of `ad h`, over a ring without additive torsion, and `r : V → W` a
linear map from a `𝔤`-module to an `𝔪`-module which intertwines the actions of `𝔪` and kills `𝔫 V`.
Then `r` intertwines the action of `z ∈ Z(U(𝔤))` with that of its image in `Z(U(𝔪))`. -/
theorem map_centralAction_eq_gradedCenterHom {V W : Type*} [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] [AddCommGroup W] [Module R W]
    [LieRingModule (gradedLevi ℒ) W] [LieModule R (gradedLevi ℒ) W] {r : V →ₗ[R] W}
    (hr : ∀ x ∈ gradedNilradical ℒ, ∀ v, r ⁅x, v⁆ = 0)
    (hr' : ∀ (m : gradedLevi ℒ) (v : V), r ⁅(m : L), v⁆ = ⁅m, r v⁆)
    (z : Subalgebra.center R (U L)) (v : V) :
    r (centralAction R L V z v) =
      centralAction R (gradedLevi ℒ) W (gradedCenterHom ℒ z) (r v) := by
  have h := apply_map_incl_gradedCenterHom hh (r ∘ₗ (representation R L V).toLinearMap.flip v)
    (fun x hx u ↦ by simpa using hr x hx (representation R L V u v)) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply] at h
  rw [centralAction_apply, centralAction_apply, ← h]
  let r' : V →ₗ⁅R, gradedLevi ℒ⁆ W := { r with map_lie' := fun {m v} ↦ hr' m v }
  exact (congrArg r (_root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie
    (gradedLevi ℒ).incl (LinearMap.id : V →ₗ[R] V) (by simp) _ v).symm).trans
      (map_representation R _ V W r' _ v)

end TauCeti
