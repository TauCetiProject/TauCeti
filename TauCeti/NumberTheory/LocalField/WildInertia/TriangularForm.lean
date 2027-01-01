/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.NumberTheory.LocalField.RamificationGroup
import Mathlib.Algebra.CharP.CharAndCard
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TriangularForm
import TauCeti.NumberTheory.LocalField.Tame.CentralInertia
import TauCeti.NumberTheory.LocalField.WildInertia.Finite
import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.Unipotent.FinTwo

/-!
# Two-dimensional representations faithful on wildly ramified inertia

Let `L/K` be a finite Galois extension of nonarchimedean local fields of residue characteristic
`p`, with group `G`, inertia group `G_0` and wild inertia group `G_1`, and let `ρ` be a
representation of `G` on a plane over a field `k` of characteristic `p` that is faithful on `G_0`.
The `p`-group `G_1` is then elementary abelian. If it is nontrivial, its fixed vectors form a line
preserved by `G`, and in a basis starting with that line `ρ` is upper triangular with diagonal
characters `ψ₁` and `ψ₂`.

* `G_1` consists of the inertia elements with `ψ₁ = ψ₂ = 1`. It acts by matrices `!![1, c τ; 0, 1]`
  for an injective homomorphism `c` from `G_1` to the additive group of `k`.
* Conjugation by `σ` multiplies `c` by `ψ₁ σ / ψ₂ σ`.
* The pair `(ψ₁, ψ₂)` embeds `G_0 / G_1` into an abelian group, so `[G_0 : G_1]` divides `q - 1`,
  for `q` the number of elements of the residue field of `K`. In particular all inertia is wild when
  `q = 2`.

This triangular form is the starting point for bounding the different of `L/K`, as in Tate's
study of mod `2` Galois representations. It concerns the local Galois group only: a global Galois
representation can be irreducible although its restrictions to decomposition groups are
triangular.

## Main results

* `TauCeti.LocalFieldsRamification.exists_conj_GL2Borel_of_lowerRamificationGroup_one_ne_bot`: the
  triangular form.
* `TauCeti.LocalFieldsRamification.isMulCommutative_and_pow_eq_one_lowerRamificationGroup_one`:
  wild inertia is elementary abelian.
* `TauCeti.LocalFieldsRamification.relIndex_lowerRamificationGroup_one_dvd_of_injOn`: the bound on
  the index of wild inertia in inertia.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_one_of_injOn`: inertia is wild
  when the residue field of the base has two elements.

## References

* H. Moon, Y. Taguchi, *Refinement of Tate's discriminant bound and non-existence theorems for mod
  `p` Galois representations*, Documenta Math. Extra Volume Kato (2003), §2.
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

open Matrix ValuativeRel

namespace TauCeti.LocalFieldsRamification

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] (p : ℕ) [CharP 𝓀[L] p]

variable {k : Type*} [Field k] [CharP k p] {ρ : (L ≃ₐ[K] L) →* GL (Fin 2) k}

include ρ in
/-- If the Galois group has a two-dimensional representation in the residue characteristic `p` that
is faithful on wild inertia, then wild inertia is an elementary abelian `p`-group. -/
theorem isMulCommutative_and_pow_eq_one_lowerRamificationGroup_one
    (hρ : Set.InjOn ρ (lowerRamificationGroup K L 1)) :
    IsMulCommutative (lowerRamificationGroup K L 1) ∧
      ∀ τ : lowerRamificationGroup K L 1, τ ^ p = 1 := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  refine (Representation.ofGL (ρ.comp (lowerRamificationGroup K L 1).subtype)
    ).isMulCommutative_and_pow_eq_one_of_isPGroup (by simp) (fun σ τ h ↦ ?_)
      (isPGroup_lowerRamificationGroup K L p one_pos)
  exact Subtype.ext (hρ σ.property τ.property (Units.ext (toLin'.injective (by simpa using h))))

include p in
/-- **Triangular form of a representation faithful on wildly ramified inertia.** Let `ρ` be a
two-dimensional representation of the Galois group of a finite extension of local fields over a
field whose characteristic is the residue characteristic. Suppose that `ρ` is faithful on inertia
and that wild inertia is nontrivial. In a suitable basis `ρ` is upper triangular. Wild inertia
consists of the elements of inertia with trivial diagonal, and acts by `!![1, c τ; 0, 1]` for an
injective homomorphism `c` to the additive group of the coefficient field. Conjugation by `σ`
multiplies `c` by the ratio of the two diagonal entries at `σ`. -/
theorem exists_conj_GL2Borel_of_lowerRamificationGroup_one_ne_bot
    (hρ : Set.InjOn ρ (lowerRamificationGroup K L 0))
    (hw : lowerRamificationGroup K L 1 ≠ ⊥) :
    ∃ (P : GL (Fin 2) k) (β : (L ≃ₐ[K] L) →* GL2Borel k)
      (c : lowerRamificationGroup K L 1 →* Multiplicative k),
      (∀ σ, (β σ : GL (Fin 2) k) = P⁻¹ * ρ σ * P) ∧
      (GL2Borel.diag.comp β).ker ⊓ lowerRamificationGroup K L 0 = lowerRamificationGroup K L 1 ∧
      Function.Injective c ∧
      (∀ τ : lowerRamificationGroup K L 1, β τ = GL2Borel.unipotentHom (c τ).toAdd) ∧
      ∀ (σ : L ≃ₐ[K] L) (τ : lowerRamificationGroup K L 1),
        (c (MulAut.conjNormal σ τ)).toAdd =
          (((GL2Borel.diag (β σ)).1 / (GL2Borel.diag (β σ)).2 : kˣ) : k) * (c τ).toAdd := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  have hG₁ := isPGroup_lowerRamificationGroup K L p one_pos
  have hle : lowerRamificationGroup K L 1 ≤ lowerRamificationGroup K L 0 :=
    lowerRamificationGroup_antitone K L zero_le_one
  obtain ⟨P, β, c, hβ, hc, hconj⟩ := MonoidHom.exists_conj_GL2Borel_of_isPGroup (ρ := ρ) hG₁
    (fun h ↦ hw ((Subgroup.eq_bot_iff_forall _).2 fun τ hτ ↦
      hρ (hle hτ) (one_mem _) (by rw [map_one, MonoidHom.mem_ker.1 (h hτ)])))
  have hβi : Set.InjOn β (lowerRamificationGroup K L 0) := fun σ hσ τ hτ h ↦
    hρ hσ hτ (by simpa [hβ] using congrArg Subtype.val h)
  refine ⟨P, β, c, hβ, le_antisymm ?_ (le_inf ?_ ?_), fun σ τ h ↦ ?_, hc, hconj⟩
  · exact (isPGroup_iff_le_lowerRamificationGroup_one inf_le_right).1
      ((GL2Borel.isPGroup_iff_le_ker_diag_comp (hβi.mono inf_le_right)).2 inf_le_left)
  · exact β.le_ker_diag_comp_of_isPGroup hG₁
  · exact hle
  · exact Subtype.ext (hβi (hle σ.property) (hle τ.property) (by rw [hc, hc, h]))

variable [IsGalois K L]

include p in
/-- If the Galois group has a two-dimensional representation in the residue characteristic that is
faithful on inertia, and wild inertia is nontrivial, then the index of wild inertia in inertia
divides `q - 1`, for `q` the cardinality of the residue field of the base. -/
theorem relIndex_lowerRamificationGroup_one_dvd_of_injOn
    (hρ : Set.InjOn ρ (lowerRamificationGroup K L 0))
    (hw : lowerRamificationGroup K L 1 ≠ ⊥) :
    (lowerRamificationGroup K L 1).relIndex (lowerRamificationGroup K L 0) ∣
      Nat.card 𝓀[K] - 1 := by
  obtain ⟨_, β, _, _, hker, _⟩ := exists_conj_GL2Borel_of_lowerRamificationGroup_one_ne_bot p hρ hw
  exact MonoidHom.relIndex_lowerRamificationGroup_one_dvd_of_ker_inf_le _ hker.le

/-- If the residue field of the base has two elements, the Galois group has a two-dimensional
representation in characteristic two that is faithful on inertia, and wild inertia is nontrivial,
then all of inertia is wild. -/
theorem lowerRamificationGroup_zero_eq_one_of_injOn {k : Type*} [Field k] [CharP k 2]
    {ρ : (L ≃ₐ[K] L) →* GL (Fin 2) k} (hK : Nat.card 𝓀[K] = 2)
    (hρ : Set.InjOn ρ (lowerRamificationGroup K L 0))
    (hw : lowerRamificationGroup K L 1 ≠ ⊥) :
    lowerRamificationGroup K L 0 = lowerRamificationGroup K L 1 := by
  have : CharP 𝓀[K] 2 := by
    let _ := Fintype.ofFinite 𝓀[K]
    exact charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hK])
  have : CharP 𝓀[L] 2 := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective 2
  have h := relIndex_lowerRamificationGroup_one_dvd_of_injOn 2 hρ hw
  rw [hK, Nat.dvd_one, Subgroup.relIndex_eq_one] at h
  exact h.antisymm (lowerRamificationGroup_antitone K L zero_le_one)

end TauCeti.LocalFieldsRamification
