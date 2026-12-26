/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.TwistedProduct

/-!
# The Kottwitz obstruction for a Levi subgroup

Let `X_w(b)` be the affine Deligne–Lusztig point locus `affineDeligneLusztigPoints σ I b w` of a
group `H` with an endomorphism `σ` and a subgroup `I` with `I ≤ σ(I)`, such as a `σ`-stable Iwahori
subgroup, for which `σ(I) = I`. A homomorphism `κ` on `H` that is compatible with `σ` and trivial on
`I` gives a necessary condition for `X_w(b)` to be nonempty: the values `κ b` and `κ w` are twisted
conjugate (`TauCeti.ADLV.exists_twistedConjugate_eq_of_nonempty`).

Suppose now that `L` is a subgroup stable under `σ`, that `x⁻¹ * w * σ x ∈ L` for some `x`, and
that `κ : L →* A` is a homomorphism compatible with `σ` and trivial on `L ∩ x⁻¹ I x`. Put
`J = x L x⁻¹ ∩ I`. If the comparison map `I ×^J (J w σ(J)) → I w σ(I)` is surjective, for instance
because `w` is a `P`-alcove element for a parabolic subgroup `P` with Levi subgroup `x L x⁻¹`, there
is a finer condition: the `σ`-conjugacy class of `b` in `H` contains the image of a `σ`-conjugacy
class `c` of `L` whose value under `κ` is that of `x⁻¹ * w * σ x`. A class of `H` can contain the
images of several classes of `L`, as for `diag(ϖ, 1)` and `diag(1, ϖ)` in the diagonal torus of
`GL₂`. So `X_w(b)` is shown to be empty only when *every* such `c` has a different value. Görtz, He
and Nie point out this example in the erratum to their paper: only for a basic class of `H` do they
get at most one class of `L`.

## Main results

* `TauCeti.ADLV.exists_mem_twistedCell_of_nonempty`: if the locus is nonempty, then `b` is
  `σ`-conjugate to an element of the twisted cell of `J`.
* `TauCeti.ADLV.exists_twistedConjClasses_map_eq_of_nonempty`: the necessary condition on `κ`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_of_forall_map_ne`: the Levi Kottwitz
  obstruction.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. **48** (2015), 647–665, Theorem 3.3.1.
* U. Görtz, X. He and S. Nie, *Erratum: P-alcoves and nonemptiness of affine Deligne–Lusztig
  varieties*, [author's version](https://www.esaga.uni-due.de/f/ulrich.goertz/pdf/Erratum-GHN.pdf),
  Proposition 0.0.2 and the example after it.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi **9**
  (2021), e9, Theorem 6.3.
-/

public section

open MonoidHom Subgroup

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {I : Subgroup H} {w b : H}

/-- Suppose that `I ≤ σ(I)`. If the comparison map `I ×^J (J w σ(J)) → I w σ(I)` is surjective and
the point locus for `b` and `w` is nonempty, then `b` is `σ`-conjugate to an element of the smaller
cell `J w σ(J)`. -/
theorem exists_mem_twistedCell_of_nonempty {J : Subgroup H} {hJ : J ≤ I} (hI : I ≤ I.map σ)
    (hsurj : Function.Surjective (TwistedProduct.toCell : TwistedProduct σ w hJ → _))
    (hX : (affineDeligneLusztigPoints σ I b w).Nonempty) :
    ∃ m ∈ twistedCell σ J w, TwistedConjClasses.mk σ m = TwistedConjClasses.mk σ b := by
  obtain ⟨_, hq⟩ := hX
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  obtain ⟨i, -, h⟩ := TwistedProduct.toCell_surjective_iff.mp hsurj _
    (doubleCoset_subset_twistedCell hI hg)
  exact ⟨_, h, by simp⟩

variable {L : Subgroup H} {σL : L →* L} {A : Type*} [Group A] {κ : L →* A} {τ : A →* A} {x : H}
  {w₀ : L}

/-- Suppose that `I ≤ σ(I)`. Let `L` be a subgroup stable under `σ`, let `κ : L →* A` be compatible
with the restriction `σL` of `σ` and an endomorphism `τ` of `A`, and trivial on the elements `a`
with `x * a * x⁻¹ ∈ I`. Let `w₀ = x⁻¹ * w * σ x` lie in `L`, and let the comparison map for
`J = x L x⁻¹ ∩ I` be surjective. If the point locus for `b` and `w` is nonempty, then some
`σ`-conjugacy class of `L` maps to the class of `b` in `H` and has the same value under `κ` as `w₀`.
-/
theorem exists_twistedConjClasses_map_eq_of_nonempty (hI : I ≤ I.map σ)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hκ : κ.comp σL = τ.comp κ)
    (hκI : ∀ a : L, x * a * x⁻¹ ∈ I → κ a = 1) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (hX : (affineDeligneLusztigPoints σ I b w).Nonempty) :
    ∃ c : σL.TwistedConjClasses, TwistedConjClasses.map L.subtype hσL c = .mk σ b ∧
      TwistedConjClasses.map κ hκ c = .mk τ (κ w₀) := by
  obtain ⟨m, hm, hmb⟩ := exists_mem_twistedCell_of_nonempty hI hsurj hX
  obtain ⟨_, ⟨⟨a, ha, rfl⟩, haI⟩, _, ⟨⟨c, hc, rfl⟩, hcI⟩, rfl⟩ := mem_twistedCell_iff.mp hm
  lift a to L using ha
  lift c to L using hc
  have hσc : (σL c : H) = σ c := DFunLike.congr_fun hσL c
  have hκc : κ (σL c) = τ (κ c) := DFunLike.congr_fun hκ c
  refine ⟨.mk σL (a * w₀ * σL c), ?_, ?_⟩
  · rw [TwistedConjClasses.map_mk, ← hmb]
    exact TwistedConjClasses.mk_eq_mk_iff.mpr ⟨x⁻¹, by simp [← hw₀, hσc, mul_assoc]⟩
  · rw [TwistedConjClasses.map_mk, map_mul, map_mul, hκc, hκI a (by simpa using haI),
      hκI c (by simpa using hcI), map_one, one_mul, mul_one]

/-- **The Levi Kottwitz obstruction.** Suppose that `I ≤ σ(I)`. Let `L` be a subgroup stable under
`σ`, let `κ : L →* A` be compatible with the restriction `σL` of `σ` and an endomorphism `τ` of `A`,
and trivial on the elements `a` with `x * a * x⁻¹ ∈ I`. Let `w₀ = x⁻¹ * w * σ x` lie in `L`, and let
the comparison map for `J = x L x⁻¹ ∩ I` be surjective. If none of the `σ`-conjugacy classes of `L`
that map to the class of `b` in `H` has the same value under `κ` as `w₀`, then the point locus for
`b` and `w` is empty. -/
theorem affineDeligneLusztigPoints_eq_empty_of_forall_map_ne (hI : I ≤ I.map σ)
    (hσL : L.subtype.comp σL = σ.comp L.subtype) (hκ : κ.comp σL = τ.comp κ)
    (hκI : ∀ a : L, x * a * x⁻¹ ∈ I → κ a = 1) (hw₀ : x⁻¹ * w * σ x = w₀)
    (hsurj : Function.Surjective (TwistedProduct.toCell :
      TwistedProduct σ w (inf_le_right : L.map (MulAut.conj x).toMonoidHom ⊓ I ≤ I) → _))
    (h : ∀ c : σL.TwistedConjClasses, TwistedConjClasses.map L.subtype hσL c = .mk σ b →
      TwistedConjClasses.map κ hκ c ≠ .mk τ (κ w₀)) :
    affineDeligneLusztigPoints σ I b w = ∅ := by
  by_contra hX
  obtain ⟨c, hc, hc'⟩ := exists_twistedConjClasses_map_eq_of_nonempty hI hσL hκ hκI hw₀ hsurj
    (Set.ne_empty_iff_nonempty.mp hX)
  exact h c hc hc'

end TauCeti.ADLV
