/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.RingTheory.MvPolynomial.VanishingOnFinset

/-!
# Joints of lines over arbitrary fields

A joint of a family of lines is a point where the incident directions span the ambient space.
In dimension `d ≥ 2`, a finite set `J` of joints of `n` lines satisfies `#J ^ (d - 1) ≤ d! * n ^ d`
(`Finset.card_pow_le_of_isJoint`).

The key estimate is that if a nonzero polynomial of degree `b` vanishes on a finite set of
joints, there are at most `b * n` of them. Remove a line carrying at most `b` joints and its
points, then repeat. If each line carries more than `b` points of the set, restriction to
the lines forces the first partials to vanish at these points. In characteristic `p > 0`,
a polynomial with zero partials has the form `Q(X ^ p)`. Applying Frobenius to the coordinates
lets us continue with `Q` over the same field, even when it is imperfect.

## References

The joints theorem is due to Guth and Katz in dimension three, and to Kaplan, Sharir and
Shustin and independently Quilodrán in general dimension. Carbery and Iliopoulou extended
the argument to arbitrary fields.

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, arXiv:0906.0558v1, Theorem 1.
* A. Carbery, M. Iliopoulou, *Counting joints in vector spaces over arbitrary fields*,
  arXiv:1403.6438v2, Theorem 1.1 and Proposition 3.1.
-/

public section

namespace Finset

section AffineSpace

variable {R V A : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V A]

/-- A point is a joint if the directions of the affine subspaces through it span the space. -/
def IsJoint (L : Finset (AffineSubspace R A)) (x : A) : Prop :=
  (⨆ ℓ ∈ L, ⨆ (_ : x ∈ ℓ), ℓ.direction) = ⊤

/-- The supremum of the directions through a joint is the whole ambient module. -/
theorem isJoint_def (L : Finset (AffineSubspace R A)) (x : A) :
    L.IsJoint x ↔ (⨆ ℓ ∈ L, ⨆ (_ : x ∈ ℓ), ℓ.direction) = ⊤ := Iff.rfl

/-- A point is a joint iff no proper submodule contains the incident directions. -/
theorem isJoint_iff {L : Finset (AffineSubspace R A)} {x : A} :
    L.IsJoint x ↔ ∀ S : Submodule R V, (∀ ℓ ∈ L, x ∈ ℓ → ℓ.direction ≤ S) → S = ⊤ := by
  simp only [isJoint_def, ← iSup_le_iff]
  exact ⟨fun h _ hS ↦ top_unique (h ▸ hS), fun h ↦ h _ le_rfl⟩

/-- Removing an affine subspace that misses a joint preserves the joint. -/
theorem IsJoint.erase [DecidableEq (AffineSubspace R A)] {L : Finset (AffineSubspace R A)}
    {x : A} (hx : L.IsJoint x) {ℓ : AffineSubspace R A} (hℓ : x ∉ ℓ) :
    (L.erase ℓ).IsJoint x := by
  refine isJoint_iff.mpr fun S hS ↦ isJoint_iff.mp hx S fun l hl hxl ↦ ?_
  exact hS l (mem_erase.mpr ⟨fun e ↦ hℓ (e ▸ hxl), hl⟩) hxl

end AffineSpace

open MvPolynomial

variable {σ K : Type*} [Field K] {L : Finset (AffineSubspace K (σ → K))}

/-- Suppose the members through a joint `x` have dimension at most one. If each line
through `x` in the family contains more than `P.totalDegree` points where `P` vanishes after
applying the field endomorphism `φ` coordinatewise, the first partials vanish at `φ ∘ x`. -/
theorem IsJoint.eval_pderiv_eq_zero [Finite σ] {x : σ → K} (hx : L.IsJoint x)
    (φ : K →+* K) {P : MvPolynomial σ K}
    (hL : ∀ ℓ ∈ L, x ∈ ℓ → Module.finrank K ℓ.direction ≤ 1)
    (hrich : ∀ ℓ ∈ L, x ∈ ℓ → ℓ.direction ≠ ⊥ → ∃ S : Finset (σ → K),
      P.totalDegree < #S ∧ ∀ y ∈ S, y ∈ ℓ ∧ eval (φ ∘ y) P = 0) (i : σ) :
    eval (φ ∘ x) (pderiv i P) = 0 := by
  classical
  let := Fintype.ofFinite σ
  -- The directional derivative after applying φ is semilinear, so its kernel is a subspace.
  let D : (σ → K) →ₛₗ[φ] K :=
    ∑ j, eval (φ ∘ x) (pderiv j P) • (φ.toSemilinearMap.comp (LinearMap.proj j))
  suffices hD : LinearMap.ker D = ⊤ by
    have hi := LinearMap.congr_fun (LinearMap.ker_eq_top.mp hD) (Pi.single i 1)
    simpa [D, LinearMap.sum_apply, Pi.single_apply, mul_ite] using hi
  refine isJoint_iff.mp hx _ fun ℓ hℓ hxℓ v hv ↦ LinearMap.mem_ker.mpr ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  -- Each point on the line gives a distinct root parameter, even after applying φ.
  have hdir := ℓ.direction.ne_bot_iff.mpr ⟨v, hv, hv0⟩
  obtain ⟨S, hS, hzero⟩ := hrich ℓ hℓ hxℓ hdir
  let g : K → σ → K := fun t ↦ x + t • v
  have hg : Function.Injective g := fun _ _ h ↦ smul_left_injective K hv0 (add_left_cancel h)
  let T := S.preimage g hg.injOn
  have hT : P.totalDegree < #(T.image φ) := by
    rw [card_image_of_injective _ φ.injective, card_preimage]
    refine hS.trans_eq (congrArg card (filter_eq_self.mpr ?_).symm)
    intro y hy
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
      ((hL ℓ hℓ hxℓ).antisymm (Submodule.one_le_finrank_iff.mpr hdir)) hv hv0
    have hyx := AffineSubspace.vsub_mem_direction (hzero y hy).1 hxℓ
    rw [vsub_eq_sub, hspan, Submodule.mem_span_singleton] at hyx
    obtain ⟨t, ht⟩ := hyx
    exact ⟨t, by simp [g, ht]⟩
  have hline := P.aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero (φ ∘ x) (φ ∘ v) _ hT
    (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have he : φ ∘ g s = (φ ∘ x) + φ s • (φ ∘ v) := by ext; simp [g]
      rw [← he]
      exact (hzero _ (mem_preimage.mp hs)).2)
  have hd := derivative_aeval_C_add_C_mul_X P (φ ∘ x) (φ ∘ v)
  rw [hline, map_zero] at hd
  have h := congrArg (Polynomial.eval 0) hd.symm
  rw [eval_aeval_C_add_C_mul_X] at h
  simpa [D, LinearMap.sum_apply, smul_eval, mul_comm] using h

/-- Let `J` be a nonempty set of joints of a family of affine subspaces of dimension at
most one. If each line in the family contains more than `P.totalDegree` points of `J`, and
`P` vanishes on `J` after a coordinatewise field endomorphism, then `P` is zero. -/
theorem eq_zero_of_eval_eq_zero_on_rich_joints [Finite σ] (J : Finset (σ → K))
    {L : Finset (AffineSubspace K (σ → K))}
    (hL : ∀ ℓ ∈ L, Module.finrank K ℓ.direction ≤ 1)
    (hne : J.Nonempty) (hJ : ∀ x ∈ J, L.IsJoint x)
    (φ : K →+* K) (P : MvPolynomial σ K)
    (hP : ∀ x ∈ J, eval (φ ∘ x) P = 0)
    (hrich : ∀ ℓ ∈ L, ℓ.direction ≠ ⊥ → ∃ S ⊆ J, P.totalDegree < #S ∧ ∀ y ∈ S, y ∈ ℓ) :
    P = 0 := by
  induction P using (measure fun Q : MvPolynomial σ K ↦ Q.totalDegree).wf.induction
      generalizing φ with
  | h P ih =>
    by_cases hd : P.totalDegree = 0
    · obtain ⟨x, hx⟩ := hne
      have h := hP x hx
      rw [totalDegree_eq_zero_iff_eq_C.mp hd] at h ⊢
      rw [eval_C] at h
      rw [h, map_zero]
    have descend (Q : MvPolynomial σ K) (hlt : Q.totalDegree < P.totalDegree)
        (ψ : K →+* K) (hQ : ∀ x ∈ J, eval (ψ ∘ x) Q = 0) : Q = 0 := by
      refine ih Q hlt ψ hQ fun ℓ hℓ hdir ↦ ?_
      obtain ⟨S, hS, hcard, hmem⟩ := hrich ℓ hℓ hdir
      exact ⟨S, hS, hlt.trans hcard, hmem⟩
    have hD (i : σ) : pderiv i P = 0 := by
      have hlt := (totalDegree_pderiv_le i P).trans_lt (Nat.sub_one_lt hd)
      refine descend _ hlt φ fun x hx ↦
        (hJ x hx).eval_pderiv_eq_zero φ (fun ℓ hℓ _ ↦ hL ℓ hℓ) ?_ i
      intro ℓ hℓ _ hdir
      obtain ⟨S, hS, hcard, hmem⟩ := hrich ℓ hℓ hdir
      exact ⟨S, hcard, fun y hy ↦ ⟨hmem y hy, hP y (hS hy)⟩⟩
    -- The degree factor forces positive characteristic. Descend at the Frobenius images
    -- of the points, without taking roots of coefficients.
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).mp
      (P.mem_range_expand_of_forall_pderiv_eq_zero (ringChar K) hD)
    have he : Q.totalDegree * ringChar K = P.totalDegree := by
      rw [← totalDegree_expand, hQ]
    have hpos := Nat.pos_of_ne_zero (he.trans_ne hd)
    have hp := CharP.char_prime_of_ne_zero K (Nat.pos_of_mul_pos_left hpos).ne'
    let : ExpChar K (ringChar K) := .prime hp
    have hlt : Q.totalDegree < P.totalDegree := by
      rw [← he]
      exact lt_mul_of_one_lt_right (Nat.pos_of_mul_pos_right hpos) hp.one_lt
    have hzero := descend Q hlt ((frobenius K (ringChar K)).comp φ)
      (fun x hx ↦ by simpa [← hQ, Function.comp_def, frobenius_def, Pi.pow_def] using hP x hx)
    rw [← hQ, hzero, map_zero]

/-- A nonzero polynomial vanishing on a set of joints of lines bounds their number by
its total degree times the number of lines. Members of dimension zero are allowed. -/
theorem card_le_totalDegree_mul_card_of_isJoint [Finite σ] (J : Finset (σ → K))
    {L : Finset (AffineSubspace K (σ → K))}
    (hL : ∀ ℓ ∈ L, Module.finrank K ℓ.direction ≤ 1) (hJ : ∀ x ∈ J, L.IsJoint x)
    {P : MvPolynomial σ K} (hP : P ≠ 0) (hzero : ∀ x ∈ J, eval x P = 0) :
    #J ≤ P.totalDegree * #L := by
  classical
  induction L using Finset.eraseInduction generalizing J with
  | _ L ih =>
    rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ℓ, hℓ, hsmall⟩ : ∃ ℓ ∈ L, #{x ∈ J | x ∈ ℓ} ≤ P.totalDegree := by
      by_contra! hrich
      refine hP (J.eq_zero_of_eval_eq_zero_on_rich_joints hL hne hJ (RingHom.id K) P hzero ?_)
      exact fun l hl _ ↦ ⟨_, filter_subset _ J, hrich l hl, fun _ hx ↦ (mem_filter.mp hx).2⟩
    have hrest := ih ℓ hℓ {x ∈ J | x ∉ ℓ} (fun l hl ↦ hL l (mem_of_mem_erase hl))
      (fun x hx ↦ (hJ x (mem_filter.mp hx).1).erase (mem_filter.mp hx).2)
      (fun x hx ↦ hzero x (mem_filter.mp hx).1)
    rw [← card_filter_add_card_filter_not (fun x ↦ x ∈ ℓ), ← card_erase_add_one hℓ,
      mul_add, mul_one, add_comm]
    exact Nat.add_le_add hrest hsmall

/-- **The joints theorem** over an arbitrary field. In dimension `d ≠ 1`, any finite set `J`
of joints of a family `L` of lines satisfies `#J ^ (d - 1) ≤ d! * #L ^ d`.
The same bound holds if the family also contains points or empty subspaces. -/
theorem card_pow_le_of_isJoint [Fintype σ] (J : Finset (σ → K))
    {L : Finset (AffineSubspace K (σ → K))}
    (hd : Fintype.card σ ≠ 1)
    (hL : ∀ ℓ ∈ L, Module.finrank K ℓ.direction ≤ 1) (hJ : ∀ x ∈ J, L.IsJoint x) :
    #J ^ (Fintype.card σ - 1) ≤ (Fintype.card σ).factorial * #L ^ Fintype.card σ := by
  by_cases hdim : Fintype.card σ = 0
  · simp [hdim]
  let d := Fintype.card σ
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : Fintype.card σ - 1 ≠ 0)]
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P, hP, hdeg, hzero⟩ := J.exists_ne_zero_totalDegree_pow_le_eval_eq_zero
  have h := J.card_le_totalDegree_mul_card_of_isJoint hL hJ hP hzero
  refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr hne)
  calc
    #J ^ (d - 1) * #J = #J ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ ≤ (P.totalDegree * #L) ^ d := Nat.pow_le_pow_left h d
    _ = P.totalDegree ^ d * #L ^ d := mul_pow _ _ _
    _ ≤ d.factorial * #J * #L ^ d := Nat.mul_le_mul_right _ hdeg
    _ = d.factorial * #L ^ d * #J := mul_right_comm _ _ _

end Finset
