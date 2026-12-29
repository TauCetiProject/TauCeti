/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic

/-!
# Nonemptiness of affine Deligne–Lusztig sets along reduction paths

Let `H` be a group with an endomorphism `σ` and a subgroup `I` with `σ(I) = I`, and write
`X_w(b) = {g I | g⁻¹ b σ(g) ∈ I w I}`. Let `j : W → H` be a homomorphism from a group `W` with a
length function `ℓ`, an endomorphism `τ` that corresponds to `σ` and involutions `s k`. Suppose that
the double cosets of `j` multiply as for the Iwahori subgroup and the simple reflections of an
Iwahori–Weyl group. This file shows that nonemptiness propagates backwards along the reduction paths
`MonoidHom.HasReductionPath` of the Deligne–Lusztig reduction method: if there is a path from `f` to
`g` and `X_{j(g)}(b)` is nonempty, then `X_{j(f)}(b)` is nonempty.

The assumptions are the multiplication rules that are used, not the axioms of a Tits system. They
can be checked directly for the Iwahori subgroup of `GL_n`, without a Tits system for the affine
Weyl group. For a Tits system the corresponding statement is
`TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_of_hasReductionPath`, which is deduced from
the existence of reduction polynomials.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mul_mul_map` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mul`: moving a factor `s` from one side of
  the double coset to the other.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_hasReductionPath`: nonemptiness propagates
  backwards along a reduction path.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §4.
-/

public section

open DoubleCoset MonoidHom

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {I : Subgroup H} {b s x w : H}

/-- **Moving `σ(s)` to the left.** Suppose that `I ⊆ σ(I)` and `s I x ⊆ I w I`. If the locus of
`x i σ(s)` is nonempty for some `i ∈ I`, then so is the locus of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_of_mul_mul_map (hI : I ≤ I.map σ)
    (h : ∀ j ∈ I, s * j * x ∈ doubleCoset w I I) {i : H} (hi : i ∈ I)
    (hne : (affineDeligneLusztigPoints σ I b (x * i * σ s)).Nonempty) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨a, ha, c, hc, hgac⟩ := mem_doubleCoset.1 hg
  obtain ⟨z, hz, rfl⟩ := hI hc
  refine ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (s * z)⁻¹, ?_, rfl⟩⟩
  have : σ.twistedConjugate b (g * (s * z)⁻¹) = s * (z * a) * x * i := by
    rw [← twistedConjugate_twistedConjugate, hgac, twistedConjugate_apply]
    simp [mul_assoc]
  rw [this]
  exact mul_mem_doubleCoset_of_mem_right (h _ (mul_mem hz ha)) hi

/-- **Moving `s` to the right.** Suppose that `σ(I) ⊆ I` and `x I σ(s) ⊆ I w I`. If the locus of
`s x` is nonempty, then so is the locus of `w`. -/
theorem affineDeligneLusztigPoints_nonempty_of_mul (hI : Set.MapsTo σ I I)
    (h : ∀ j ∈ I, x * j * σ s ∈ doubleCoset w I I)
    (hne : (affineDeligneLusztigPoints σ I b (s * x)).Nonempty) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
  obtain ⟨a, ha, c, hc, hgac⟩ := mem_doubleCoset.1 hg
  refine ⟨_, mem_affineDeligneLusztigPoints_iff.2 ⟨g * (a * s), ?_, rfl⟩⟩
  have : σ.twistedConjugate b (g * (a * s)) = x * (c * σ a) * σ s := by
    rw [← twistedConjugate_twistedConjugate, hgac, twistedConjugate_apply]
    simp [mul_assoc]
  rw [this]
  exact h _ (mul_mem hc (hI ha))

/-- **Nonemptiness propagates backwards along reduction paths.** Let `σ(I) = I`, and let
`j : W → H` be a homomorphism that intertwines an endomorphism `τ` of `W` with `σ`. Let `s k` be
involutions in `W` and let `ℓ` be a function on `W`, with the following properties.

* `hleft`, `hright`: `j(s k) I j(w) ⊆ I j(s k w) I` if `ℓ(s k w) > ℓ(w)`, and
  `j(w) I j(τ(s k)) ⊆ I j(w τ(s k)) I` if `ℓ(w τ(s k)) > ℓ(w)`.
* `hmeet`: `j(t) I j(t)` meets `I j(t) I` for `t = τ(s k)`.
* `hexch`: if `ℓ(s k w τ(s k)⁻¹) = ℓ(w)`, then `s k` lowers the length of `w` from the left, or
  `τ(s k)` lowers it from the right, or `s k w = w τ(s k)`.

If there is a reduction path from `f` to `g` and the locus of `b` and `j(g)` is nonempty, then so is
the locus of `b` and `j(f)`. -/
theorem affineDeligneLusztigPoints_nonempty_of_hasReductionPath {W κ : Type*} [Group W]
    {τ : W →* W} {ℓ : W → ℕ} {s : κ → W} {j : W →* H} (hI : I.map σ = I)
    (hj : ∀ w, σ (j w) = j (τ w)) (hs : ∀ k, s k * s k = 1)
    (hleft : ∀ k w, ℓ w < ℓ (s k * w) →
      ∀ g ∈ I, j (s k) * g * j w ∈ doubleCoset (j (s k * w)) I I)
    (hright : ∀ k w, ℓ w < ℓ (w * τ (s k)) →
      ∀ g ∈ I, j w * g * j (τ (s k)) ∈ doubleCoset (j (w * τ (s k))) I I)
    (hmeet : ∀ k, ∃ g ∈ I, j (τ (s k)) * g * j (τ (s k)) ∈ doubleCoset (j (τ (s k))) I I)
    (hexch : ∀ k w, ℓ (s k * w * (τ (s k))⁻¹) = ℓ w →
      ℓ (s k * w) < ℓ w ∨ ℓ (w * τ (s k)) < ℓ w ∨ s k * w = w * τ (s k))
    {n : ℕ} {f g : W} (h : τ.HasReductionPath ℓ s n f g)
    (hg : (affineDeligneLusztigPoints σ I b (j g)).Nonempty) :
    (affineDeligneLusztigPoints σ I b (j f)).Nonempty := by
  have hs' (k w) : s k * (s k * w) = w := by rw [← mul_assoc, hs, one_mul]
  have hτ (k) : τ (s k) * τ (s k) = 1 := by rw [← map_mul, hs, map_one]
  have hτ' (k) : (τ (s k))⁻¹ = τ (s k) := inv_eq_of_mul_eq_one_left (hτ k)
  -- Both conjugation steps with `ℓ(s f) < ℓ(f)`.
  have hconj {k f} (hlt : ℓ (s k * f) < ℓ f)
      (hne : (affineDeligneLusztigPoints σ I b (j (s k * f * (τ (s k))⁻¹))).Nonempty) :
      (affineDeligneLusztigPoints σ I b (j f)).Nonempty := by
    refine affineDeligneLusztigPoints_nonempty_of_mul_mul_map (s := j (s k)) (x := j (s k * f))
      hI.ge ?_ (one_mem I) ?_
    · simpa only [hs'] using hleft k (s k * f) (by rwa [hs'])
    · rwa [mul_one, hj, ← map_mul, ← hτ']
  induction h with
  | refl => exact hg
  | @conj _ f _ k hk _ ih =>
    have ih := ih hg
    rcases hexch k f hk with hlt | hlt | heq
    · exact hconj hlt ih
    · have hf : f * τ (s k) * τ (s k) = f := by rw [mul_assoc, hτ, mul_one]
      refine affineDeligneLusztigPoints_nonempty_of_mul (s := j (s k)) (x := j (f * τ (s k)))
        (fun x hx ↦ hI ▸ Subgroup.mem_map_of_mem σ hx) ?_ ?_
      · simpa only [hj, hf] using hright k (f * τ (s k)) (by rwa [hf])
      · rwa [← map_mul, ← mul_assoc, ← hτ']
    · rwa [heq, mul_inv_cancel_right] at ih
  | conj_of_lt k hk _ _ ih => exact hconj (by omega) (ih hg)
  | @mul _ f _ k hk hk' _ ih =>
    obtain ⟨i, hi, hi'⟩ := hmeet k
    refine affineDeligneLusztigPoints_nonempty_of_mul_mul_map (s := j (s k)) (x := j (s k * f))
      hI.ge ?_ hi ?_
    · simpa only [hs'] using hleft k (s k * f) (by rw [hs']; omega)
    · -- `s f` is longer than `s f τ(s)`, and `τ(s) i τ(s)` lies in `I τ(s) I`.
      have hx : s k * f * (τ (s k))⁻¹ * τ (s k) = s k * f := inv_mul_cancel_right _ _
      obtain ⟨a, ha, c, hc, hac⟩ := mem_doubleCoset.1 hi'
      have hmem := mul_mem_doubleCoset_of_mem_right
        (hright k (s k * f * (τ (s k))⁻¹) (by rw [hx]; omega) a ha) hc
      rw [hx] at hmem
      have heq : j (s k * f) * i * σ (j (s k)) =
          j (s k * f * (τ (s k))⁻¹) * a * j (τ (s k)) * c := by
        rw [hj]
        calc _ = j (s k * f * (τ (s k))⁻¹) * (j (τ (s k)) * i * j (τ (s k))) := by
              nth_rw 1 [← hx]
              simp only [map_mul, mul_assoc]
          _ = _ := by rw [hac]; simp only [mul_assoc]
      rw [heq, affineDeligneLusztigPoints_congr σ b (doubleCoset_eq_of_mem hmem)]
      exact ih hg

end TauCeti.ADLV
