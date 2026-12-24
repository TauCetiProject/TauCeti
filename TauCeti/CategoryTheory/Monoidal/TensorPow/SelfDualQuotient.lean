/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The quotient of a tensor power by the cups, and the Jones–Wenzl projection

Let `V` be an object of a monoidal category with a self-duality. This file is about the largest
quotient of the tensor power `tensorPow V n` on which the Temperley–Lieb generators vanish.

Suppose that objects `Q 0, Q 1, …` are given with an isomorphism `𝟙_ C ≅ Q 0` and morphisms
`m n : V ⊗ Q n ⟶ Q (n + 1)`, such that `m 0` is an isomorphism and `m (n + 1)` is a cokernel of the
cup, as a morphism from `tensorPow V n` to `V ⊗ Q (n + 1)`. If the evaluation of the self-duality
is an epimorphism, then the iterated product `tensorPow V n ⟶ Q n` is the universal morphism which
kills the generators: a morphism out of `tensorPow V n` kills the generators if and only if it
factors through the iterated product, and then the factorization is unique
(`TauCeti.tlGen_comp_eq_zero_iff_existsUnique`). For the standard representation of `SL₂` the
objects `Q n` are the binary forms of degree `n`, in every characteristic.

If moreover the quantum integers `[1], …, [n]` at the loop value are units, then the Jones–Wenzl
projection exists, and it is a splitting of this quotient: `Q n` is the image of the Jones–Wenzl
projection acting on `tensorPow V n` (`TauCeti.exists_comp_eq_tensorPowTLHom_jonesWenzl`).

## References

* H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5–9.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : C}

section Quotient

variable {Q : ℕ → C} (r₀ : 𝟙_ C ⟶ Q 0) (m : ∀ n, V ⊗ Q n ⟶ Q (n + 1))

/-- The iterated product `tensorPow V n ⟶ Q n` of morphisms `V ⊗ Q n ⟶ Q (n + 1)`. -/
def tensorPowQuotient : (n : ℕ) → (tensorPow V n ⟶ Q n)
  | 0 => r₀
  | n + 1 => V ◁ tensorPowQuotient n ≫ m n

@[simp]
theorem tensorPowQuotient_zero : tensorPowQuotient r₀ m 0 = r₀ :=
  (rfl)

theorem tensorPowQuotient_succ (n : ℕ) :
    tensorPowQuotient r₀ m (n + 1) = V ◁ tensorPowQuotient r₀ m n ≫ m n :=
  (rfl)

variable [Preadditive C] [MonoidalPreadditive C] [ExactPairing V V]

/-- If the products are zero on the cups, then the iterated product kills the Temperley–Lieb
generators. -/
theorem tlGen_comp_tensorPowQuotient
    (h0 : ∀ n, tensorPowCup V n ≫ tensorPowQuotient r₀ m (n + 2) = 0) {n i : ℕ} (hi : i + 1 < n) :
    tlGen V n i ≫ tensorPowQuotient r₀ m n = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [tlGen_zero, Category.assoc, h0, Limits.comp_zero]
    | succ i =>
      rw [tlGen_succ_succ, tensorPowQuotient_succ, ← whiskerLeft_comp_assoc, ih (by omega),
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

/-- If every morphism `tensorPow V n ⟶ V ⊗ W` which kills the generators factors through `r`, then
every morphism `V ⊗ tensorPow V n ⟶ W` which kills the generators away from the first factor
factors through `V ◁ r`. -/
private theorem exists_eq_whiskerLeft_comp {n : ℕ} {P W : C} (r : tensorPow V n ⟶ P)
    (hr : ∀ g : tensorPow V n ⟶ V ⊗ W, (∀ i, i + 1 < n → tlGen V n i ≫ g = 0) → ∃ s, g = r ≫ s)
    (g : V ⊗ tensorPow V n ⟶ W) (hg : ∀ i, i + 1 < n → V ◁ tlGen V n i ≫ g = 0) :
    ∃ s, g = V ◁ r ≫ s := by
  let e {X : C} := tensorLeftHomEquiv X V V W
  obtain ⟨s, hs⟩ := hr (e g) fun i hi ↦ e.symm.injective <| by
    rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, hg i hi]
    simp [e, tensorLeftHomEquiv]
  refine ⟨e.symm s, ?_⟩
  rw [← tensorLeftHomEquiv_symm_naturality, ← hs, Equiv.symm_apply_apply]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The cap at the first two factors of each tensor power is an epimorphism if the evaluation is. -/
private theorem epi_tensorPowCap [Epi (ε_ V V)] : ∀ n, Epi (tensorPowCap V n)
  | 0 => by
    -- The cap on two factors is the evaluation up to unitors and an associator.
    have : Epi (ε_ V V ▷ 𝟙_ C) := by rw [MonoidalCategory.whiskerRight_id]; infer_instance
    rw [tensorPowCap_def]
    -- The tensor power with exponent zero is the unit object.
    exact inferInstanceAs (Epi ((α_ V V (𝟙_ C)).inv ≫ ε_ V V ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom))
  | n + 1 => epi_of_epi_fac (whiskerLeft_tensorPowCup_comp_tensorPowCap V n)

/-- Every morphism out of `tensorPow V n` which kills the Temperley–Lieb generators factors through
the iterated product, if the evaluation of the self-duality is an epimorphism, `r₀` and `m 0` are
isomorphisms and every morphism out of `V ⊗ Q (n + 1)` which kills the cup factors through
`m (n + 1)`.

This is only the existence of a factorization. For the universal property one also needs that the
iterated product kills the generators (`tlGen_comp_tensorPowQuotient`, if the products are zero on
the cups) and that factorizations are unique (`epi_tensorPowQuotient`, if `r₀` and all `m n` are
epimorphisms); see `tlGen_comp_eq_zero_iff_existsUnique`. -/
theorem tensorPowQuotient_exists_desc [IsIso r₀] [IsIso (m 0)] [Epi (ε_ V V)]
    (hm : ∀ (n : ℕ) (W : C) (s : V ⊗ Q (n + 1) ⟶ W),
      tensorPowCup V n ≫ V ◁ tensorPowQuotient r₀ m (n + 1) ≫ s = 0 → ∃ t, s = m (n + 1) ≫ t)
    {n : ℕ} {W : C} (g : tensorPow V n ⟶ W) (hg : ∀ i, i + 1 < n → tlGen V n i ≫ g = 0) :
    ∃ s, g = tensorPowQuotient r₀ m n ≫ s := by
  induction n generalizing W with
  | zero => exact ⟨inv r₀ ≫ g, by rw [tensorPowQuotient_zero, IsIso.hom_inv_id_assoc]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := exists_eq_whiskerLeft_comp (tensorPowQuotient r₀ m n) (fun g hg ↦ ih g hg) g
      fun i hi ↦ by rw [← tlGen_succ_succ]; exact hg (i + 1) (by omega)
    cases n with
    | zero =>
      refine ⟨inv (m 0) ≫ s, ?_⟩
      rw [tensorPowQuotient_succ, Category.assoc, IsIso.hom_inv_id_assoc, hs]
    | succ n =>
      have := epi_tensorPowCap (V := V) n
      obtain ⟨t, rfl⟩ := hm n W s <| by
        have h := hg 0 (by omega)
        rwa [tlGen_zero, Category.assoc, ← Limits.comp_zero (f := tensorPowCap V n), cancel_epi,
          hs] at h
      exact ⟨t, by rw [tensorPowQuotient_succ, Category.assoc, hs]⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The iterated product is an epimorphism if each product is. Here tensoring with `V` preserves
epimorphisms because `V` is self-dual. -/
theorem epi_tensorPowQuotient [Epi r₀] [∀ n, Epi (m n)] (n : ℕ) :
    Epi (tensorPowQuotient r₀ m n) := by
  induction n with
  | zero => rwa [tensorPowQuotient_zero]
  | succ n ih =>
    have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction V V)
    have : Epi (V ◁ tensorPowQuotient r₀ m n) :=
      inferInstanceAs (Epi ((tensorLeft V).map (tensorPowQuotient r₀ m n)))
    rw [tensorPowQuotient_succ]
    exact epi_comp _ _

/-- **The iterated product is the universal morphism which kills the Temperley–Lieb generators.**
A morphism out of `tensorPow V n` kills the generators if and only if it factors through the
iterated product, and then the factorization is unique. The hypotheses are that the evaluation of
the self-duality is an epimorphism, `r₀` and `m 0` are isomorphisms, all `m n` are epimorphisms, the
products are zero on the cups (`h0`), and every morphism out of `V ⊗ Q (n + 1)` which kills the cup
factors through `m (n + 1)` (`hm`). -/
theorem tlGen_comp_eq_zero_iff_existsUnique [IsIso r₀] [IsIso (m 0)] [∀ n, Epi (m n)]
    [Epi (ε_ V V)] (h0 : ∀ n, tensorPowCup V n ≫ tensorPowQuotient r₀ m (n + 2) = 0)
    (hm : ∀ (n : ℕ) (W : C) (s : V ⊗ Q (n + 1) ⟶ W),
      tensorPowCup V n ≫ V ◁ tensorPowQuotient r₀ m (n + 1) ≫ s = 0 → ∃ t, s = m (n + 1) ≫ t)
    {n : ℕ} {W : C} (g : tensorPow V n ⟶ W) :
    (∀ i, i + 1 < n → tlGen V n i ≫ g = 0) ↔ ∃! s, tensorPowQuotient r₀ m n ≫ s = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := tensorPowQuotient_exists_desc r₀ m hm g hg
    have := epi_tensorPowQuotient r₀ m n
    exact ⟨s, rfl, fun t ht ↦ (cancel_epi _).1 ht⟩
  · rintro ⟨s, rfl, -⟩ i hi
    rw [← Category.assoc, tlGen_comp_tensorPowQuotient r₀ m h0 hi, Limits.zero_comp]

end Quotient

section JonesWenzl

open TemperleyLieb

variable {R : Type w} [CommRing R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] [ExactPairing V V] {δ : R} (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))

/-- On a morphism out of a tensor power which kills the generators, the Temperley–Lieb algebra acts
through its augmentation. -/
theorem tensorPowTLHom_comp_eq_aug_smul {n : ℕ} {W : C} {r : tensorPow V n ⟶ W}
    (hr : ∀ i, i + 1 < n → tlGen V n i ≫ r = 0) (x : TemperleyLieb R δ n) :
    (tensorPowTLHom V hδ n x).asHom ≫ r = aug x • r := by
  induction x using TemperleyLieb.induction with
  | e i => rw [tensorPowTLHom_e, aug_e, zero_smul]; exact hr i (by omega)
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, Linear.smul_comp, Category.id_comp,
      Algebra.algebraMap_self_apply]
  | add x y hx hy =>
    rw [map_add, map_add, add_smul, ← hx, ← hy, End.add_asHom, Preadditive.add_comp]
  | mul x y hx hy =>
    rw [map_mul, map_mul, End.mul_asHom, Category.assoc, hx, Linear.comp_smul, hy, smul_smul]

/-- A generator followed by the action of an element which it kills is zero. -/
private theorem tlGen_comp_tensorPowTLHom {n : ℕ} {x : TemperleyLieb R δ n}
    (hx : ∀ i, x * e δ i = 0) {i : ℕ} (hi : i + 1 < n) :
    tlGen V n i ≫ (tensorPowTLHom V hδ n x).asHom = 0 := by
  have h := congrArg (fun y ↦ (tensorPowTLHom V hδ n y).asHom) (hx ⟨i, by omega⟩)
  rwa [map_mul, tensorPowTLHom_e, End.mul_asHom, map_zero, End.zero_asHom] at h

/-- **The Jones–Wenzl projection splits the universal quotient.** Let `r : tensorPow V n ⟶ P` be an
epimorphism which kills the Temperley–Lieb generators and through which every endomorphism of
`tensorPow V n` that kills the generators factors; the iterated product `tensorPowQuotient` is an
example, under the hypotheses of `tlGen_comp_eq_zero_iff_existsUnique`. If the quantum integers
`[1], …, [n]` are units, then `r` has a section `s` with `r ≫ s` the action of the Jones–Wenzl
projection. So `P` is the image of the projection. -/
theorem exists_comp_eq_tensorPowTLHom_jonesWenzl {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) {P : C} (r : tensorPow V n ⟶ P) [Epi r]
    (hr : ∀ i, i + 1 < n → tlGen V n i ≫ r = 0)
    (hd : ∀ g : tensorPow V n ⟶ tensorPow V n, (∀ i, i + 1 < n → tlGen V n i ≫ g = 0) →
      ∃ s, g = r ≫ s) :
    ∃ s : P ⟶ tensorPow V n,
      s ≫ r = 𝟙 P ∧ r ≫ s = (tensorPowTLHom V hδ n (jonesWenzl δ n)).asHom := by
  obtain ⟨s, hs⟩ := hd _ fun i hi ↦ tlGen_comp_tensorPowTLHom hδ (jonesWenzl_mul_e h) hi
  refine ⟨s, ?_, hs.symm⟩
  rw [← cancel_epi r, ← Category.assoc, ← hs, tensorPowTLHom_comp_eq_aug_smul hδ hr,
    aug_jonesWenzl, one_smul, Category.comp_id]

end JonesWenzl

end TauCeti
