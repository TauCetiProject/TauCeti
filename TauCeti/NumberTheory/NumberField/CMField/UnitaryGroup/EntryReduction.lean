/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Idempotent

/-!
# Independent reduction of entry-constrained adelic isometries

The simultaneous reduction of an integral isometry subgroup defined by identity entries is the
product of its placewise images at a finite family of places in distinct conjugation orbits.
A lift for one coordinate can be made the identity away from that place and its conjugate while
preserving both the form and the required entries. This applies to the reduced Bessel subgroup
and its unipotent subgroup without identifying the image at each individual place.

The product-of-images statement follows `New.Filling.mem_reducedImage_besselS_iff_forall_place`
in `grh/src/New/Spanning/Unfolding/ReducedGroups.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  Matrix NumberField

namespace Subgroup

/-- Reductions of integral isometries specified by identity entries can be prescribed
independently at places in distinct conjugation orbits, as long as each prescribed value lies in
the corresponding local image. The coefficient maps may be residue maps or higher reductions.
A place fixed by conjugation may be included once. -/
theorem map_matrix_pi_eq_pi_of_conjPlace {E n J : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] [Finite J] {A : Matrix n n (integralAdeles (𝓞 E) E)}
    (H : Subgroup (unitaryGroupOf A)) {r : n → n → Prop}
    (hH : ∀ g : unitaryGroupOf A, g ∈ H ↔ ∀ i j, r i j →
      ((g : GL n (integralAdeles (𝓞 E) E)) : Matrix n n (integralAdeles (𝓞 E) E)) i j =
        (1 : Matrix n n (integralAdeles (𝓞 E) E)) i j)
    (v : J → HeightOneSpectrum (𝓞 E)) (hv : Function.Injective v)
    (hconj : ∀ i j, v i = (v j).conjPlace → i = j)
    {S : J → Type*} [∀ j, CommRing (S j)] (f : ∀ j, (v j).adicCompletionIntegers E →+* S j) :
    let ρ := fun j ↦ (GeneralLinearGroup.map ((f j).comp (integralProj E (v j)))).comp
      (unitaryGroupOf A).subtype
    H.map (MonoidHom.pi ρ) = Subgroup.pi Set.univ (fun j ↦ H.map (ρ j)) := by
  classical
  let T (j : J) : Set (HeightOneSpectrum (𝓞 E)) := {v j, (v j).conjPlace}
  let e (j : J) : integralAdeles (𝓞 E) E := ⟨indicatorOne (T j), indicatorOne_mem_integralAdeles _⟩
  have he (j : J) : IsIdempotentElem (e j) :=
    Subtype.ext (isIdempotentElem_indicatorOne (K := E) (T j)).eq
  have heStar (j : J) : star (e j) = e j := by
    apply Subtype.ext
    rw [IsCMField.coe_star_integralAdeles]
    have hT : conjPlace ⁻¹' T j = T j := by
      ext w
      simp only [T, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      have h : w.conjPlace = v j ↔ w = (v j).conjPlace :=
        ⟨fun h ↦ by simpa using congrArg conjPlace h, fun h ↦ by simp [h]⟩
      have hinj : Function.Injective (conjPlace (E := E)) :=
        Function.Involutive.injective conjPlace_conjPlace
      rw [h, hinj.eq_iff, or_comm]
    exact (star_indicatorOne (T j)).trans (congrArg indicatorOne hT)
  have h₁ (j : J) : integralProj E (v j) (e j) = 1 := by
    apply Subtype.ext
    rw [coe_integralProj_apply]
    exact indicatorOne_apply_of_mem (by simp [T])
  have h₀ (i j : J) (hij : i ≠ j) : integralProj E (v i) (e j) = 0 := by
    apply Subtype.ext
    rw [coe_integralProj_apply]
    have hvne : v i ≠ v j := fun h ↦ hij (hv h)
    have hcne : v i ≠ (v j).conjPlace := fun h ↦ hij (hconj i j h)
    exact indicatorOne_apply_of_notMem (by simp [T, hvne, hcne])
  exact H.map_matrix_pi_eq_pi_of_isIdempotentElem hH
    (fun j ↦ (f j).comp (integralProj E (v j))) e he heStar
    (fun j ↦ by simp [h₁ j]) (fun i j hij ↦ by simp [h₀ i j hij])

end Subgroup
