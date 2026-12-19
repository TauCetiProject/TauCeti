/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Sections of a homomorphism and sections of the map on quotients

Let `π : E →* W` be a homomorphism, `R` a normal subgroup of `E` and `P` a normal subgroup of `W`
with `π R ≤ P`, so that `π` induces `π̄ : E ⧸ R →* W ⧸ P`. Assume that `π` is injective on `R` and
that `π` maps `R` onto `P`. Then the sections `φ` of `π` with `φ P ≤ R` correspond bijectively to
the sections of `π̄`: a section `φ` induces a section of `π̄`, and a section `s` of `π̄` lifts
uniquely, because the coset `s (w P)` contains exactly one element over `w`.

When `R` is the graph of a homomorphism `ρ : P →* E` with `π ∘ ρ = id`, the sections `φ` with
`φ P ≤ R` are the sections extending `ρ`.

## Main results

* `MonoidHom.eq_of_apply_eq_of_mk_eq`: an element of `E` is determined by its image under `π` and
  its class modulo `R`, if `R` meets `ker π` trivially.
* `MonoidHom.quotientSectionEquiv`: the bijection between sections of `π` that map `P` into `R`
  and sections of the induced map `E ⧸ R →* W ⧸ P`.
* `MonoidHom.quotientSectionEquiv_apply_mk` and
  `MonoidHom.mk_quotientSectionEquiv_symm_apply`: its value on a class, in both directions.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

namespace MonoidHom

variable {E W : Type*} [Group E] [Group W] (π : E →* W) {R : Subgroup E}

/-- If `R` meets the kernel of `π` trivially, two elements of `E` with the same image under `π`
and the same class modulo `R` are equal. -/
theorem eq_of_apply_eq_of_mk_eq (hker : Disjoint R π.ker) {x y : E} (hπ : π x = π y)
    (hR : (x : E ⧸ R) = y) : x = y := by
  have hmem : x⁻¹ * y ∈ R := QuotientGroup.eq.mp hR
  have hk : x⁻¹ * y ∈ π.ker := by rw [mem_ker, map_mul, map_inv, hπ, inv_mul_cancel]
  exact inv_mul_eq_one.mp (Subgroup.disjoint_def.mp hker hmem hk)

variable [R.Normal] {P : Subgroup W} [P.Normal]

/-- **Sections of `π` through a normal subgroup.** Let `π : E →* W`, `R` normal in `E` and `P`
normal in `W` with `R ≤ π⁻¹ P`. If `π` is injective on `R` and maps `R` onto `P`, then the
sections of `π` that map `P` into `R` correspond to the sections of the induced map
`E ⧸ R →* W ⧸ P`. The section `φ` goes to the map `w P ↦ φ w R`. -/
noncomputable def quotientSectionEquiv (hR : R ≤ P.comap π) (hker : Disjoint R π.ker)
    (hP : P ≤ R.map π) :
    {φ : W →* E // (∀ w, π (φ w) = w) ∧ P ≤ R.comap φ} ≃
      {s : W ⧸ P →* E ⧸ R //
        ∀ w : W, QuotientGroup.map R P π hR (s (w : W ⧸ P)) = (w : W ⧸ P)} := by
  refine Equiv.ofBijective
    (fun φ => ⟨QuotientGroup.map P R φ.val φ.property.2, fun w => by
      simp only [QuotientGroup.map_mk, φ.property.1 w]⟩) ⟨?_, ?_⟩
  · intro φ₁ φ₂ h
    refine Subtype.ext (MonoidHom.ext fun w => ?_)
    -- the value of the induced map on the class of `w`, by the definition of the map on quotients
    have h' : ((φ₁.val w : E) : E ⧸ R) = (φ₂.val w : E) :=
      DFunLike.congr_fun (Subtype.ext_iff.mp h) (w : W ⧸ P)
    exact eq_of_apply_eq_of_mk_eq π hker ((φ₁.property.1 w).trans (φ₂.property.1 w).symm) h'
  · rintro ⟨s, hs⟩
    have key : ∀ w : W, ∃ e : E, π e = w ∧ (e : E ⧸ R) = s (w : W ⧸ P) := by
      intro w
      obtain ⟨e₀, he₀⟩ := QuotientGroup.mk_surjective (s (w : W ⧸ P))
      have h1 : ((π e₀ : W) : W ⧸ P) = (w : W ⧸ P) := by
        have h := hs w
        rwa [← he₀, QuotientGroup.map_mk] at h
      obtain ⟨r, hr, hrπ⟩ := Subgroup.mem_map.mp (hP (QuotientGroup.eq.mp h1))
      refine ⟨e₀ * r, by rw [map_mul, hrπ, mul_inv_cancel_left], ?_⟩
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := R) r).mpr hr, mul_one, he₀]
    choose f hfπ hfs using key
    have hmul : ∀ a b, f (a * b) = f a * f b := fun a b ↦
      eq_of_apply_eq_of_mk_eq π hker (by simp only [map_mul, hfπ])
        (by simp only [hfs, QuotientGroup.mk_mul, map_mul])
    have hfP : P ≤ R.comap (MonoidHom.mk' f hmul) := by
      intro p hp
      obtain ⟨r, hr, hrp⟩ := Subgroup.mem_map.mp (hP hp)
      have hfr : f p = r := eq_of_apply_eq_of_mk_eq π hker (by rw [hfπ, hrp]) (by
        rw [hfs, (QuotientGroup.eq_one_iff (N := P) p).mpr hp,
          (QuotientGroup.eq_one_iff (N := R) r).mpr hr, map_one])
      have hmem : f p ∈ R := hfr ▸ hr
      exact Subgroup.mem_comap.mpr hmem
    refine ⟨⟨MonoidHom.mk' f hmul, hfπ, hfP⟩, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    refine QuotientGroup.induction_on x fun w => ?_
    exact hfs w

variable (hR : R ≤ P.comap π) (hker : Disjoint R π.ker) (hP : P ≤ R.map π)

/-- The map on quotients induced by a section `φ` sends the class of `w` to the class of `φ w`. -/
@[simp]
theorem quotientSectionEquiv_apply_mk
    (φ : {φ : W →* E // (∀ w, π (φ w) = w) ∧ P ≤ R.comap φ}) (w : W) :
    (quotientSectionEquiv π hR hker hP φ).val (w : W ⧸ P) = ((φ.val w : E) : E ⧸ R) :=
  (rfl)

/-- The section of `π` attached to a section `s` of the map on quotients lies over `s`. -/
theorem mk_quotientSectionEquiv_symm_apply
    (s : {s : W ⧸ P →* E ⧸ R //
      ∀ w : W, QuotientGroup.map R P π hR (s (w : W ⧸ P)) = (w : W ⧸ P)}) (w : W) :
    (((quotientSectionEquiv π hR hker hP).symm s).val w : E ⧸ R) = s.val (w : W ⧸ P) := by
  have h := DFunLike.congr_fun
    (Subtype.ext_iff.mp ((quotientSectionEquiv π hR hker hP).apply_symm_apply s)) (w : W ⧸ P)
  rwa [quotientSectionEquiv_apply_mk] at h

end MonoidHom
