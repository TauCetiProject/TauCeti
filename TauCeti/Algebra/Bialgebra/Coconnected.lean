/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Flag.Induction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Coconnected bialgebras

A bialgebra `A` over a commutative semiring `R` is *coconnected* when it carries an exhaustive
increasing filtration `A₀ ⊆ A₁ ⊆ ⋯` by submodules, starting with the line `A₀ = R ∙ 1`, along
which the comultiplication is filtered: `Δ(Aₙ) ⊆ ∑_{i + j = n} Aᵢ ⊗ Aⱼ`. For the coordinate Hopf
algebra of an affine group over a field this is the coalgebraic form of unipotence (Milne,
Theorem 14.5, and Waterhouse, Theorem 8.3); the comparison with the comodule definition of
unipotence is in `TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected`.

This file proves the two properties of the definition that make it useful there.

* The image of a coconnected bialgebra under a surjective coalgebra map sending `1` to `1` is
  coconnected (`TauCeti.Bialgebra.IsCoconnected.of_surjective`): push the filtration forward.
  Contravariantly, a closed subgroup of an affine group with coconnected coordinate algebra again
  has a coconnected coordinate algebra.
* Over a field, every nonzero comodule over a coconnected bialgebra has a nonzero fixed vector,
  a vector `v` with coaction `v ↦ v ⊗ 1` (`TauCeti.Bialgebra.IsCoconnected.hasNonzeroFixedVector`).
  No finiteness is assumed on the comodule or on the bialgebra.

The proof of the second statement runs down the filtration. Suppose that `M` has no nonzero fixed
vector, so that `m ↦ ρ(m) - m ⊗ 1` is injective. If the coaction of `m` lies in `M ⊗ Aₙ₊₁`, let
`x` be its image in `M ⊗ (A ⧸ Aₙ)`. Coassociativity and the filtration of `Δ` show that the
coaction of `M`, applied to the first factor of `x`, lands in `M ⊗ 1 ⊗ (A ⧸ Aₙ)`; the counit
then identifies it with `x` with `1` inserted, so `x` is killed by the injective map
`(m ↦ ρ(m) - m ⊗ 1) ⊗ id`. Hence `x = 0`, and the coaction of `m` lies in `M ⊗ Aₙ`. At the
bottom of the filtration the same argument, with `A ⧸ 0` in place of `A ⧸ Aₙ`, shows `m = 0`.

## Main declarations

* `TauCeti.Bialgebra.IsCoconnected`: the existence of a coconnected filtration.
* `TauCeti.Bialgebra.IsCoconnected.of_surjective`: coconnectedness passes to images under
  surjective coalgebra maps preserving `1`.
* `TauCeti.Bialgebra.IsCoconnected.hasNonzeroFixedVector`: over a field, every nonzero comodule
  over a coconnected bialgebra has a nonzero fixed vector.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14, Definition 14.4 and Theorem 14.5.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66,
  Springer (1979), §8.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra

universe u v w x

section Semiring

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- **Coconnected bialgebras.** A bialgebra `A` over `R` is coconnected when it has an exhaustive
increasing filtration `A₀ ⊆ A₁ ⊆ ⋯` by submodules with `A₀ = R ∙ 1` such that the
comultiplication satisfies `Δ(Aₙ) ⊆ ∑_{i + j = n} Aᵢ ⊗ Aⱼ`. Here `Aᵢ ⊗ Aⱼ` denotes the image of
`Aᵢ ⊗[R] Aⱼ` in `A ⊗[R] A`. -/
def IsCoconnected : Prop :=
  ∃ F : ℕ → Submodule R A, Monotone F ∧ F 0 = R ∙ (1 : A) ∧ ⨆ n, F n = ⊤ ∧
    ∀ n, (F n).map (Coalgebra.comul (R := R) (A := A)) ≤
      ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk R A A) (F p.1) (F p.2)

variable {R A}

/-- Membership in `TauCeti.Bialgebra.IsCoconnected`: the existence of a coconnected filtration. -/
theorem isCoconnected_iff : IsCoconnected R A ↔
    ∃ F : ℕ → Submodule R A, Monotone F ∧ F 0 = R ∙ (1 : A) ∧ ⨆ n, F n = ⊤ ∧
      ∀ n, (F n).map (Coalgebra.comul (R := R) (A := A)) ≤
        ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk R A A) (F p.1) (F p.2) :=
  Iff.rfl

/-- **Images of coconnected bialgebras are coconnected.** If `f : A → B` is a surjective
coalgebra map with `f 1 = 1` and `A` is coconnected, so is `B`: the images of a coconnected
filtration of `A` form one of `B`. For coordinate algebras of affine groups this says that a
closed subgroup of a group with coconnected coordinate algebra has a coconnected coordinate
algebra. -/
theorem IsCoconnected.of_surjective {B : Type w} [Semiring B] [Bialgebra R B] (f : A →ₗc[R] B)
    (hf : Function.Surjective f) (hf1 : f 1 = 1) (hA : IsCoconnected R A) :
    IsCoconnected R B := by
  obtain ⟨F, hmono, h0, htop, hcomul⟩ := hA
  refine ⟨fun n ↦ (F n).map (f : A →ₗ[R] B), fun m n hmn ↦ Submodule.map_mono (hmono hmn), ?_,
    ?_, fun n ↦ ?_⟩
  · simp [h0, Submodule.map_span, hf1]
  · rw [← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact hf
  · rw [← Submodule.map_comp, ← CoalgHomClass.map_comp_comul, Submodule.map_comp]
    refine (Submodule.map_mono (hcomul n)).trans ?_
    simp only [Submodule.map_iSup]
    refine iSup₂_mono fun p _ ↦ ?_
    rw [Submodule.map_map₂, Submodule.map₂_map_map]
    -- both bilinear maps send `(a, b)` to `f a ⊗ f b`
    rfl

end Semiring

section Field

variable {k : Type u} {H : Type v} {M : Type w} [Field k] [Ring H] [Bialgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

open Comodule

/-- Applying the counit to the middle factor after coacting on the first factor of `M ⊗ Q` is the
identity of `M ⊗ Q`. -/
private theorem lTensor_counit_comp_assoc_comp_rTensor_coact (Q : Type x) [AddCommGroup Q]
    [Module k Q] :
    (TensorProduct.lid k Q ∘ₗ (Coalgebra.counit (R := k) (A := H)).rTensor Q).lTensor M ∘ₗ
        (TensorProduct.assoc k M H Q).toLinearMap ∘ₗ
          (coact (R := k) (C := H) (M := M)).rTensor Q = LinearMap.id := by
  ext m q
  have key : ∀ t : M ⊗[k] H,
      (TensorProduct.lid k Q ∘ₗ (Coalgebra.counit (R := k) (A := H)).rTensor Q).lTensor M
          (TensorProduct.assoc k M H Q (t ⊗ₜ q)) =
        TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := H)).lTensor M t) ⊗ₜ q := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m h => simp [TensorProduct.smul_tmul]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  simpa [rid_lTensor_counit_coact] using key (coact (R := k) (C := H) (M := M) m)

/-- Coassociativity of the coaction, with a linear map `g` applied to the right factor: coacting on
the first factor of `(id ⊗ g)(ρ m)` gives `(id ⊗ (id ⊗ g) ∘ Δ)(ρ m)`. -/
private theorem assoc_rTensor_coact_lTensor_coact {Q : Type x} [AddCommGroup Q] [Module k Q]
    (g : H →ₗ[k] Q) (m : M) :
    TensorProduct.assoc k M H Q ((coact (R := k) (C := H) (M := M)).rTensor Q
        (g.lTensor M (coact (R := k) (C := H) m))) =
      ((g.lTensor H ∘ₗ Coalgebra.comul).lTensor M) (coact (R := k) (C := H) m) := by
  have e : (coact (R := k) (C := H) (M := M)).rTensor Q (g.lTensor M (coact (R := k) (C := H) m)) =
      g.lTensor (M ⊗[k] H) ((coact (R := k) (C := H) (M := M)).rTensor H (coact m)) := by
    simp only [← LinearMap.comp_apply]
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_assoc]
  rw [e, LinearMap.lTensor_tensor]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    coassoc_apply, LinearMap.lTensor_comp]

/-- **One step down the filtration.** Let `V` and `W` be submodules of `H` such that the
comultiplication of every element of `W`, followed by the projection of its right factor onto
`H ⧸ V`, lies in `1 ⊗ (H ⧸ V)`. If `m ↦ ρ(m) - m ⊗ 1` is injective on `M`, then every vector of
`M` whose coaction lies in `M ⊗ W` has its coaction in `M ⊗ V`. -/
private theorem coact_mem_range_lTensor_of_injective (V W : Submodule k H)
    (hVW : (W.map (Coalgebra.comul (R := k) (A := H))).map (V.mkQ.lTensor H) ≤
      LinearMap.range (TensorProduct.mk k H (H ⧸ V) 1))
    (hφ : Function.Injective
      (coact (R := k) (C := H) (M := M) - (TensorProduct.mk k M H).flip 1))
    {m : M} (hm : coact (R := k) (C := H) m ∈ LinearMap.range (W.subtype.lTensor M)) :
    coact (R := k) (C := H) m ∈ LinearMap.range (V.subtype.lTensor M) := by
  let ρ := coact (R := k) (C := H) (M := M)
  rw [← LinearMap.exact_iff.mp
    (lTensor_exact M (LinearMap.exact_subtype_mkQ V) V.mkQ_surjective), LinearMap.mem_ker]
  set y := V.mkQ.lTensor M (ρ m)
  -- coacting on the first factor of `y` gives `(id ⊗ (id ⊗ π) ∘ Δ)(ρ m)`, by coassociativity
  have hassoc := assoc_rTensor_coact_lTensor_coact (M := M) V.mkQ m
  -- by `hVW`, it lies in `M ⊗ 1 ⊗ (H ⧸ V)`
  have hle : LinearMap.range ((V.mkQ.lTensor H ∘ₗ Coalgebra.comul ∘ₗ W.subtype).lTensor M) ≤
      LinearMap.range ((TensorProduct.mk k H (H ⧸ V) 1).lTensor M) := by
    rw [LinearMap.lTensor_def, LinearMap.lTensor_def]
    refine TensorProduct.range_map_mono le_rfl ?_
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
    exact hVW
  obtain ⟨s, hs⟩ := hm
  obtain ⟨z, hz⟩ := hle ⟨s, rfl⟩
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp, LinearMap.comp_apply, hs, ← hassoc] at hz
  -- the counit identifies `z` with `y`
  let e : H ⊗[k] (H ⧸ V) →ₗ[k] (H ⧸ V) :=
    TensorProduct.lid k (H ⧸ V) ∘ₗ (Coalgebra.counit (R := k) (A := H)).rTensor (H ⧸ V)
  have he : e ∘ₗ TensorProduct.mk k H (H ⧸ V) 1 = LinearMap.id := by
    ext q
    simp [e]
  have hzy : z = y := by
    have h := congr(e.lTensor M $hz)
    rw [← LinearMap.comp_apply (e.lTensor M), ← LinearMap.lTensor_comp, he, LinearMap.lTensor_id,
      LinearMap.id_apply] at h
    rw [h]
    exact congr($(lTensor_counit_comp_assoc_comp_rTensor_coact (M := M) (H := H) (H ⧸ V)) y)
  -- so `y` is killed by the injective map `(ρ - (· ⊗ 1)) ⊗ id`
  have hfix : (ρ - (TensorProduct.mk k M H).flip 1).rTensor (H ⧸ V) y = 0 := by
    apply (TensorProduct.assoc k M H (H ⧸ V)).injective
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub, ← hz, hzy, map_zero, sub_eq_zero]
    have h : (TensorProduct.mk k H (H ⧸ V) 1).lTensor M =
        (TensorProduct.assoc k M H (H ⧸ V)).toLinearMap ∘ₗ
          ((TensorProduct.mk k M H).flip 1).rTensor (H ⧸ V) := by
      -- both sides send `m ⊗ q` to `m ⊗ (1 ⊗ q)`
      ext m q
      rfl
    exact congr($h y)
  exact Module.Flat.rTensor_preserves_injective_linearMap _ hφ (hfix.trans (map_zero _).symm)

variable {F : ℕ → Submodule k H}

/-- The bottom step of the filtration, measured against the zero submodule: the comultiplication
of an element of `k ∙ 1` lies in `1 ⊗ H`. -/
private theorem map_lTensor_mkQ_bot_map_comul_le (h0 : F 0 = k ∙ (1 : H)) :
    ((F 0).map (Coalgebra.comul (R := k) (A := H))).map ((⊥ : Submodule k H).mkQ.lTensor H) ≤
      LinearMap.range (TensorProduct.mk k H (H ⧸ ⊥) 1) := by
  rw [h0, Submodule.map_span, Submodule.map_span, Submodule.span_le, Set.image_singleton,
    Set.image_singleton, Set.singleton_subset_iff, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul]
  exact ⟨_, rfl⟩

/-- The positive steps of the filtration: modulo `Fₙ` in the right factor, the comultiplication of
an element of `Fₙ₊₁` only retains its component in `F₀ ⊗ Fₙ₊₁ = 1 ⊗ Fₙ₊₁`. -/
private theorem map_lTensor_mkQ_map_comul_le (hmono : Monotone F) (h0 : F 0 = k ∙ (1 : H))
    (hcomul : ∀ n, (F n).map (Coalgebra.comul (R := k) (A := H)) ≤
      ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk k H H) (F p.1) (F p.2))
    (n : ℕ) :
    ((F (n + 1)).map (Coalgebra.comul (R := k) (A := H))).map ((F n).mkQ.lTensor H) ≤
      LinearMap.range (TensorProduct.mk k H (H ⧸ F n) 1) := by
  refine (Submodule.map_mono (hcomul (n + 1))).trans ?_
  simp only [Submodule.map_iSup]
  refine iSup₂_le fun p hp ↦ ?_
  rw [Submodule.map_map₂, Submodule.map₂_le]
  intro a ha b hb
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.2 (n + 1) with h | h
  · have hb0 : (F n).mkQ b = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hmono (Nat.lt_succ_iff.mp h) hb)
    simp [hb0]
  · rw [show p.1 = 0 by omega, h0, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    exact ⟨c • (F n).mkQ b, by simp⟩

omit [Comodule k H M] in
/-- An exhaustive increasing filtration of `H` is exhaustive on `M ⊗ H`: every element lies in
some `M ⊗ Fₙ`. -/
private theorem exists_mem_range_lTensor_subtype (hmono : Monotone F) (htop : ⨆ n, F n = ⊤)
    (t : M ⊗[k] H) : ∃ n, t ∈ LinearMap.range ((F n).subtype.lTensor M) := by
  induction t using TensorProduct.inductionOn with
  | tmul m a =>
    obtain ⟨n, ha⟩ := (Submodule.mem_iSup_of_directed F hmono.directed_le).mp
      (htop ▸ Submodule.mem_top : a ∈ ⨆ n, F n)
    exact ⟨n, m ⊗ₜ ⟨a, ha⟩, rfl⟩
  | add x y hx hy =>
    obtain ⟨n₁, hx⟩ := hx
    obtain ⟨n₂, hy⟩ := hy
    have hle {i : ℕ} (hi : i ≤ max n₁ n₂) : LinearMap.range ((F i).subtype.lTensor M) ≤
        LinearMap.range ((F (max n₁ n₂)).subtype.lTensor M) := by
      rw [LinearMap.lTensor_def, LinearMap.lTensor_def]
      exact TensorProduct.range_map_mono le_rfl (by simpa using hmono hi)
    exact ⟨max n₁ n₂, add_mem (hle (le_max_left _ _) hx) (hle (le_max_right _ _) hy)⟩

/-- **Coconnected bialgebras have fixed vectors.** Over a field, every nonzero comodule over a
coconnected bialgebra has a nonzero vector `v` with coaction `v ↦ v ⊗ 1`. Neither the comodule
nor the bialgebra need be finite-dimensional. -/
theorem IsCoconnected.hasNonzeroFixedVector [Nontrivial M] (hH : IsCoconnected k H) :
    HasNonzeroFixedVector k H M := by
  obtain ⟨F, hmono, h0, htop, hcomul⟩ := hH
  by_contra hfix
  -- without a nonzero fixed vector, `m ↦ ρ(m) - m ⊗ 1` is injective
  have hφ : Function.Injective
      (coact (R := k) (C := H) (M := M) - (TensorProduct.mk k M H).flip 1) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    by_contra hm0
    exact hfix ((hasNonzeroFixedVector_iff (k := k)).mpr ⟨m, hm0, by simpa [sub_eq_zero] using hm⟩)
  -- going down the filtration, every vector whose coaction lies in `M ⊗ Fₙ` vanishes
  have hzero (n : ℕ) : ∀ m : M, coact (R := k) (C := H) m ∈
      LinearMap.range ((F n).subtype.lTensor M) → m = 0 := by
    induction n with
    | zero =>
      intro m hm
      obtain ⟨s, hs⟩ := coact_mem_range_lTensor_of_injective ⊥ (F 0)
        (map_lTensor_mkQ_bot_map_comul_le h0) hφ hm
      rw [Subsingleton.elim s 0, map_zero] at hs
      rw [← rid_lTensor_counit_coact (R := k) (C := H) m, ← hs, map_zero, map_zero]
    | succ n ih =>
      exact fun m hm ↦ ih m (coact_mem_range_lTensor_of_injective _ _
        (map_lTensor_mkQ_map_comul_le hmono h0 hcomul n) hφ hm)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨n, hn⟩ := exists_mem_range_lTensor_subtype hmono htop (coact (R := k) (C := H) m)
  exact hm (hzero n m hn)

end Field

end TauCeti.Bialgebra
