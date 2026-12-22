/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Noncommutative.Simple
public import TauCeti.Algebra.TensorProduct.Galois
public import Mathlib.Algebra.Central.Basic

/-!
# Crossed products with coefficients in a scalar extension of a Galois extension

Let `L / F` be a field extension with finite Galois group `G`, let `K` be a commutative
`F`-algebra, and let `c` be a crossed system over `K` with coefficients `K ⊗[F] L`, in which `G`
acts through the factor `L`. The coefficient ring is in general not a field: for `K = L` it has
zero divisors as soon as `G` is nontrivial. The crossed product is central over `K`, it is simple
when `K` is a field, and its rank over a nontrivial `K` is the square of the order of `G`.

## Main results

* `TauCeti.CrossedSystem.Algebra.eq_zero_of_forall_mul_action_sub_eq_zero`: the action is free.
* `TauCeti.CrossedSystem.Algebra.isSimpleRing_of_isGaloisGroup`: simplicity for a field `K`.
* `TauCeti.CrossedSystem.Algebra.isCentral_of_isGaloisGroup`: centrality over `K`.
* `TauCeti.CrossedSystem.Algebra.finrank_eq_card_sq_of_isGaloisGroup`: the rank over `K`.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

open scoped TensorProduct

namespace TauCeti.CrossedSystem.Algebra

universe u v w x

variable {F : Type u} {L : Type v} {K : Type w} {G : Type x} [Field F] [Field L]
  [_root_.Algebra F L]
  [Group G] [MulSemiringAction G L]

section Faithful

variable [CommRing K] [_root_.Algebra F K] [FaithfulSMul G L]
  (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` act faithfully on the field extension `L / F`, and let the automorphisms of the
crossed system on `K ⊗[F] L` act through the factor `L`. Then the action is free: for `g ≠ 1`,
only `y = 0` satisfies `y * (g s - s) = 0` for all `s`. -/
theorem eq_zero_of_forall_mul_action_sub_eq_zero
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) :
    ∀ g ≠ 1, ∀ y : K ⊗[F] L, (∀ s, y * (c.action g s - s) = 0) → y = 0 := by
  intro g hg y hy
  obtain ⟨l, hl⟩ : ∃ l : L, g • l ≠ l := by
    by_contra h
    push Not at h
    exact hg (eq_of_smul_eq_smul fun l : L => by rw [h, one_smul])
  have hunit : IsUnit ((1 : K) ⊗ₜ[F] (g • l - l)) :=
    (IsUnit.mk0 _ (sub_ne_zero.2 hl)).map
      (Algebra.TensorProduct.includeRight : L →ₐ[F] K ⊗[F] L)
  refine hunit.mul_left_eq_zero.1 ?_
  rw [TensorProduct.tmul_sub, ← hc]
  exact hy _

end Faithful

variable [IsGaloisGroup G F L]

section CommRing

variable [CommRing K] [_root_.Algebra F K] (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` be a Galois group of the field extension `L / F`. For a nontrivial `K`, the rank over
`K` of a crossed product of `G` with coefficients `K ⊗[F] L` is the square of the order of `G`. For
an infinite `G` both numbers are `0`. -/
theorem finrank_eq_card_sq_of_isGaloisGroup [Nontrivial K] :
    Module.finrank K (Algebra c) = Nat.card G ^ 2 := by
  rw [finrank_eq_card_mul, Module.finrank_baseChange, ← IsGaloisGroup.card_eq_finrank G F L, sq]

variable [Finite G]

/-- The automorphism `g` of the crossed system, read on `L ⊗[F] K`, is `σ ⊗ id` where `σ` is the
automorphism of `L` given by `g`. -/
private theorem comm_map_eq_action
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) (g : G) (y : L ⊗[F] K) :
    Algebra.TensorProduct.comm F L K (TensorProduct.map
        (IsGaloisGroup.mulEquivAlgEquiv G F L g).toLinearMap LinearMap.id y) =
      c.action g (Algebra.TensorProduct.comm F L K y) := by
  induction y using TensorProduct.inductionOn with
  | tmul l x => simp [hc]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Let `G` be a finite Galois group of the field extension `L / F`, and let the automorphisms of
the crossed system on `K ⊗[F] L` act through the factor `L`. Then each ideal of `K ⊗[F] L` stable
under `G` is extended from its contraction to `K`. -/
theorem map_comap_includeLeft_eq_of_forall_action_mem
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l))
    (J : Ideal (K ⊗[F] L)) (hJ : ∀ g, ∀ s ∈ J, c.action g s ∈ J) :
    (J.comap (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom).map
      (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom = J := by
  have := IsGaloisGroup.isGalois G F L
  have := (IsGaloisGroup.of_isGalois F L).isInvariant
  set e := Algebra.TensorProduct.comm F L K
  have hstab (σ : L ≃ₐ[F] L) (y : L ⊗[F] K) (hy : y ∈ J.comap e) :
      TensorProduct.map σ.toLinearMap LinearMap.id y ∈ J.comap e := by
    obtain ⟨g, rfl⟩ := (IsGaloisGroup.mulEquivAlgEquiv G F L).surjective σ
    have h := hJ g (e y) hy
    rw [← comm_map_eq_action c hc] at h
    exact h
  have hI := Ideal.map_comap_includeRight_eq_of_forall_map_mem
    (k := F) (L := L) (A := K) (J.comap e) hstab
  refine le_antisymm Ideal.map_comap_le fun s hs => ?_
  have hs' : e.symm s ∈ J.comap e := by simpa using hs
  rw [← hI] at hs'
  have hle : ((J.comap e).comap
          (Algebra.TensorProduct.includeRight : K →ₐ[F] L ⊗[F] K).toRingHom).map
        (Algebra.TensorProduct.includeRight : K →ₐ[F] L ⊗[F] K).toRingHom ≤
      ((J.comap (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom).map
        (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom).comap e :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      have ha' : a ⊗ₜ[F] (1 : L) ∈ J := by simpa [e] using ha
      simpa [e] using Ideal.mem_map_of_mem
        (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom
        (Ideal.mem_comap.2 ha')
  simpa using hle hs'

/-- Let `G` be a finite Galois group of the field extension `L / F`, and let the automorphisms of
the crossed system on `K ⊗[F] L` act through the factor `L`. Then the crossed product is central
over `K`, for each commutative `F`-algebra `K`. -/
theorem isCentral_of_isGaloisGroup
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) :
    _root_.Algebra.IsCentral K (Algebra c) where
  out a ha := by
    have := IsGaloisGroup.faithful (G := G) (A := F) (B := L)
    have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
    have := IsGaloisGroup.isGalois G F L
    have := (IsGaloisGroup.of_isGalois F L).isInvariant
    obtain ⟨s, hs, rfl⟩ :=
      (mem_center_iff c (eq_zero_of_forall_mul_action_sub_eq_zero c hc) a).1 ha
    set e := Algebra.TensorProduct.comm F L K
    obtain ⟨r, hr⟩ := (GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
      (e.symm s)).1 fun σ => by
        obtain ⟨g, rfl⟩ := (IsGaloisGroup.mulEquivAlgEquiv G F L).surjective σ
        apply e.injective
        rw [comm_map_eq_action c hc, e.apply_symm_apply, hs]
    have hrs : algebraMap K (K ⊗[F] L) r = s := by
      simpa [e, Algebra.TensorProduct.algebraMap_apply] using congrArg e hr
    rw [← hrs, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r

end CommRing

section Field

variable [Field K] [_root_.Algebra F K] [Finite G] (c : CrossedSystem K (K ⊗[F] L) G)

/-- Let `G` be a finite Galois group of the field extension `L / F`, let `K` be a field, and let
the automorphisms of the crossed system on `K ⊗[F] L` act through the factor `L`. Then the crossed
product is a simple ring. -/
theorem isSimpleRing_of_isGaloisGroup
    (hc : ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l)) : IsSimpleRing (Algebra c) := by
  have := IsGaloisGroup.faithful (G := G) (A := F) (B := L)
  have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
  have := IsGaloisGroup.finiteDimensional G F L
  have hS : Nontrivial (K ⊗[F] L) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  refine (isSimpleRing_iff c (eq_zero_of_forall_mul_action_sub_eq_zero c hc)).2
    ⟨hS, fun J hJ => ?_⟩
  rw [← map_comap_includeLeft_eq_of_forall_action_mem c hc J hJ]
  rcases Ideal.eq_bot_or_top
    (J.comap (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[F] L).toRingHom) with h | h
  · exact Or.inl (by rw [h, Ideal.map_bot])
  · exact Or.inr (by rw [h, Ideal.map_top])

end Field

/-- The assumption on the automorphisms is satisfied: there is a crossed system with trivial factor
on `K ⊗[F] L` in which `G` acts through `L`. For `K = L` the coefficient ring is `L ⊗[F] L`. -/
example [CommRing K] [_root_.Algebra F K] :
    ∃ c : CrossedSystem K (K ⊗[F] L) G,
      ∀ g x l, c.action g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l) := by
  have := IsGaloisGroup.commutes (G := G) (A := F) (B := L)
  let σ (g : G) : K ⊗[F] L ≃ₐ[K] K ⊗[F] L :=
    Algebra.TensorProduct.congr AlgEquiv.refl (MulSemiringAction.toAlgEquiv F L g)
  have hσ (g : G) (x : K) (l : L) : σ g (x ⊗ₜ[F] l) = x ⊗ₜ[F] (g • l) := by simp [σ]
  have hmul (g h : G) (d : K ⊗[F] L) : σ g (σ h d) = σ (g * h) d := by
    induction d using TensorProduct.inductionOn with
    | tmul x l => simp only [hσ, mul_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact ⟨⟨σ, fun _ _ => 1, fun _ => rfl, fun g h d => by simp [hmul], fun _ _ _ => by simp⟩, hσ⟩

end TauCeti.CrossedSystem.Algebra
