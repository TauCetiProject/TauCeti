/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Continuous.StableLattice.CoeffRing
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly

/-!
# Conjugating representations over `PadicAlgCl ℓ` into `GL_n(O_E)`

Let `Γ` be a compact group. A continuous representation `ρ : Γ → GL_n(PadicAlgCl ℓ)` is conjugate to
a continuous representation `u : Γ → GL_n(O_E)` for a finite extension `E` of `ℚ_ℓ` inside
`PadicAlgCl ℓ`, and `E` may be chosen to contain a prescribed finite extension. In fact this holds
for every large enough coefficient ring `O_E` (`TauCeti.PadicAlgCl.CoeffRing`). Equivalently, a
continuous representation of `Γ` on a finite-dimensional `PadicAlgCl ℓ`-vector space is the
extension of scalars of one on a finite free `O_E`-module.

Compactness is needed: for the character `ℤ → (PadicAlgCl ℓ)ˣ` with `1 ↦ ℓ` no conjugate has entries
of norm at most `1`.

## Main results

* `TauCeti.PadicAlgCl.CoeffRing.eventually_exists_integral_conj_GL`: the statement for every large
  enough coefficient ring.
* `TauCeti.ContinuousRep.exists_integral_conj_GL`: the statement for a finite Galois extension `E`
  of `ℚ_ℓ` containing a given finite extension.
* `TauCeti.ContinuousRep.eventually_exists_iso_ofFramed`: the statement for representations on
  finite-dimensional vector spaces.
* `TauCeti.ContinuousRep.exists_map_eq_charpoly`: the characteristic polynomials of such a
  representation have coefficients in the valuation ring of `PadicAlgCl ℓ`.

## References

* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, §2.1.
* K. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(μ_p)`*, §2.
-/

public section

open Filter Matrix Polynomial Valued

namespace TauCeti

variable {Γ n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℕ} [Fact ℓ.Prime]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- **Integral conjugates over large coefficient rings.** A continuous representation
`ρ : Γ → GL_n(PadicAlgCl ℓ)` of a compact group is conjugate to a continuous representation with
values in `GL_n(O)`, for every large enough coefficient ring `O`. -/
theorem PadicAlgCl.CoeffRing.eventually_exists_integral_conj_GL
    (ρ : Γ →ₜ* GL n (PadicAlgCl ℓ)) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ (P : GL n (PadicAlgCl ℓ)) (u : Γ →ₜ* GL n O.val),
      ∀ g, P⁻¹ * ρ g * P = GeneralLinearGroup.map (algebraMap O.val (PadicAlgCl ℓ)) (u g) := by
  let r : Γ →* Matrix n n (PadicAlgCl ℓ) := (Units.coeHom _).comp (ρ : Γ →* GL n (PadicAlgCl ℓ))
  have hr : Continuous r := Units.continuous_val.comp ρ.continuous
  filter_upwards [eventually_exists_isLatticeIn hr] with O ⟨u, hu⟩
  obtain ⟨P, hP⟩ := MonoidHom.isLatticeIn_iff.1 hu
  -- The entries of `u` are entries of `P⁻¹ ρ P`, so they are continuous.
  have hu : Continuous u := by
    refine continuous_matrix fun i j ↦ continuous_induced_rng.2 ?_
    have h : Continuous fun g ↦ ((P⁻¹).val * r g * P.val) i j := by fun_prop
    exact h.congr fun g ↦ congrFun₂ (hP g) i j
  refine ⟨P, ⟨u.toHomUnits, (MonoidHom.continuous_iff_continuous_val _).2 hu⟩, fun g ↦ ?_⟩
  exact Units.ext (hP g)

namespace ContinuousRep

/-- **Integral conjugates.** A continuous representation `ρ : Γ → GL_n(PadicAlgCl ℓ)` of a compact
group is conjugate to a continuous representation with values in `GL_n(O_E)` for a finite Galois
extension `E` of `ℚ_ℓ` in `PadicAlgCl ℓ`, which may be chosen to contain a given finite extension
`K`. Here `O_E` is the ring `CoeffRing.ofField E` of the elements of `E` of norm at most `1`. -/
theorem exists_integral_conj_GL (ρ : Γ →ₜ* GL n (PadicAlgCl ℓ))
    (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K] :
    ∃ E : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), K ≤ E.toIntermediateField ∧
      ∃ (P : GL n (PadicAlgCl ℓ)) (u : Γ →ₜ* GL n (PadicAlgCl.CoeffRing.ofField E).val),
        ∀ g, P⁻¹ * ρ g * P = GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) (u g) := by
  let K' : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    { toIntermediateField := IntermediateField.normalClosure ℚ_[ℓ] K (PadicAlgCl ℓ)
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  obtain ⟨O, hO, h⟩ := ((eventually_ge_atTop (PadicAlgCl.CoeffRing.ofField K')).and
    (PadicAlgCl.CoeffRing.eventually_exists_integral_conj_GL ρ)).exists
  obtain ⟨E, rfl⟩ := PadicAlgCl.CoeffRing.ofField_surjective O
  exact ⟨E, (IntermediateField.le_normalClosure K).trans
    (PadicAlgCl.CoeffRing.ofField_le_iff.1 hO), h⟩

variable {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [TopologicalSpace V]
  [IsModuleTopology (PadicAlgCl ℓ) V]

/-- **Integral forms over large coefficient rings.** A continuous representation of a compact group
on a `PadicAlgCl ℓ`-vector space with a finite basis indexed by `n` is isomorphic to the extension
of scalars of a continuous representation on `O^n`, for every large enough coefficient ring `O`. -/
theorem eventually_exists_iso_ofFramed (b : Module.Basis n (PadicAlgCl ℓ) V)
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) :
    ∀ᶠ O : PadicAlgCl.CoeffRing ℓ in atTop, ∃ u : Γ →ₜ* GL n O.val,
      Nonempty (Iso (ofFramed (framedMap (algebraMap O.val (PadicAlgCl ℓ))
        (continuous_algebraMap O.val _) u)) ρ) := by
  filter_upwards [PadicAlgCl.CoeffRing.eventually_exists_integral_conj_GL (frame b ρ)]
    with O ⟨P, u, hu⟩
  obtain ⟨e⟩ := (nonempty_iso_ofFramed_iff (framedMap (algebraMap O.val (PadicAlgCl ℓ))
    (continuous_algebraMap O.val _) u) (frame b ρ)).2 ⟨P, fun g ↦ by
      have h : framedMap (algebraMap O.val (PadicAlgCl ℓ)) (continuous_algebraMap O.val _) u g =
        P⁻¹ * frame b ρ g * P := by
        rw [hu g]
        exact Units.ext (coe_framedMap_apply _ _ u g)
      rw [h]
      group⟩
  exact ⟨u, ⟨e.trans (ofFramedFrameIso b ρ)⟩⟩

/-- **Integrality of characteristic polynomials.** The characteristic polynomials of a
continuous representation of a compact group over `PadicAlgCl ℓ` have coefficients in the valuation
ring. -/
theorem exists_map_eq_charpoly [FiniteDimensional (PadicAlgCl ℓ) V]
    (ρ : ContinuousRep Γ (PadicAlgCl ℓ) V) (g : Γ) :
    ∃ q : 𝒪[PadicAlgCl ℓ][X], q.Monic ∧
      q.map (algebraMap 𝒪[PadicAlgCl ℓ] (PadicAlgCl ℓ)) = (ρ g).charpoly := by
  obtain ⟨O, u, ⟨e⟩⟩ :=
    (eventually_exists_iso_ofFramed (Module.finBasis (PadicAlgCl ℓ) V) ρ).exists
  refine ⟨(u g).val.charpoly.map (algebraMap O.val 𝒪[PadicAlgCl ℓ]),
    (Matrix.charpoly_monic _).map _, ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← e.charpoly_apply_eq,
    charpoly_ofFramed_apply, coe_framedMap_apply, Matrix.charpoly_map]

end ContinuousRep

end TauCeti
