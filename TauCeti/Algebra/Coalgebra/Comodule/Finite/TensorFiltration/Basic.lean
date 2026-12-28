/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Module.Filtration.Basic
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Module.Filtration.Jump

/-!
# Tensor filtrations of finite comodules

Let `H` be a bialgebra over a field `k`. A *tensor filtration* over `H` equips every finite comodule
`M` with a decreasing filtration `Fᵃ M`, `a ∈ ℤ`, by subspaces, exhaustive and separated, such that

* every morphism `g : M ⟶ N` is strict: `g(Fᵃ M) = g(M) ∩ Fᵃ N`;
* the filtration of a tensor product is the convolution of the filtrations:
  `Fᵃ (M ⊗ N) = ∑ᵢ Fⁱ M ⊗ F^(a - i) N`.

When `H` is the coordinate ring of an affine group `G`, this is a filtration of the forgetful
functor from the finite representations of `G` to vector spaces, or a `G`-filtration for short.

Strictness contains functoriality, and says that each step is an exact functor. No condition on the
unit is needed: the filtration of the trivial representation `k` is everything up to the step `0`
and zero after it (`TauCeti.TensorFiltration.step_tensorUnit`).

The steps are plain subspaces, so this definition is meant for a base field. Over a ring one would
also ask that they be locally direct summands.

## Main definitions

* `TauCeti.TensorFiltration`: tensor filtrations over a bialgebra.

## Main results

* `TauCeti.TensorFiltration.comap_step_of_mono` and `TauCeti.TensorFiltration.map_step_of_epi`: the
  filtration of a subobject is the induced one, and that of a quotient is the quotient filtration.
* `TauCeti.TensorFiltration.step_tensorUnit`: the filtration of the tensor unit.
* `TauCeti.TensorFiltration.mem_step_biproduct_iff` and `TauCeti.TensorFiltration.step_prod`:
  the filtration on finite direct sums and concrete binary products.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, Definition 5.40. The conditions listed there do not mention that the
  filtrations are exhaustive and separated.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4, §4.1,
  where the filtrations are exhaustive and separated.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace TauCeti

universe u v

variable (k : Type u) (H : Type v) [Field k] [Semiring H] [Bialgebra k H]

/-- A tensor filtration over a bialgebra `H` over a field: a decreasing, exhaustive and separated
filtration of every finite comodule, for which morphisms are strict and tensor products are filtered
by convolution. -/
@[ext]
structure TensorFiltration where
  /-- The step `Fᵃ M` of the filtration of a finite comodule `M`. -/
  step (M : FGComoduleCat.{u, v, u} k H) (a : ℤ) : Submodule k M
  /-- The filtrations are decreasing. -/
  step_antitone (M : FGComoduleCat.{u, v, u} k H) : Antitone (step M)
  /-- The filtrations are exhaustive. -/
  iSup_step (M : FGComoduleCat.{u, v, u} k H) : ⨆ a, step M a = ⊤
  /-- The filtrations are separated. -/
  iInf_step (M : FGComoduleCat.{u, v, u} k H) : ⨅ a, step M a = ⊥
  /-- Morphisms are strict. -/
  isStrict {M N : FGComoduleCat.{u, v, u} k H} (g : M ⟶ N) :
    g.hom.toLinearMap.IsStrict (step M) (step N)
  /-- A step of a tensor product is the sum of the tensor products of the steps of the factors. -/
  step_tensorObj (M N : FGComoduleCat.{u, v, u} k H) (a : ℤ) :
    step (M ⊗ N) a = ⨆ i, Submodule.map₂ (TensorProduct.mk k M N) (step M i) (step N (a - i))

namespace TensorFiltration

attribute [simp] iSup_step iInf_step

variable {k H} (F : TensorFiltration k H) {M N : FGComoduleCat.{u, v, u} k H}

/-- Morphisms preserve every step. -/
theorem map_mem_step (g : M ⟶ N) {a : ℤ} {m : M} (hm : m ∈ F.step M a) : g m ∈ F.step N a :=
  (F.isStrict g).le_comap a hm

/-- The filtration of a subobject is the induced one. -/
theorem comap_step_of_mono (g : M ⟶ N) [Mono g] (a : ℤ) :
    (F.step N a).comap g.hom.toLinearMap = F.step M a := by
  -- As a vector space over `k`, the bialgebra `H` is an additive group, hence free and flat.
  let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  exact (F.isStrict g).comap_eq_of_injective (FGComoduleCat.injective_of_mono g) a

/-- The filtration of a quotient is the quotient filtration. -/
theorem map_step_of_epi (g : M ⟶ N) [Epi g] (a : ℤ) :
    (F.step M a).map g.hom.toLinearMap = F.step N a :=
  (F.isStrict g).map_eq_of_surjective (FGComoduleCat.surjective_of_epi g) a

/-- The tensor product of vectors in the steps `i` and `j` lies in the step `i + j`. -/
theorem tmul_mem_step {i j : ℤ} {m : M} {n : N} (hm : m ∈ F.step M i) (hn : n ∈ F.step N j) :
    m ⊗ₜ[k] n ∈ F.step (M ⊗ N) (i + j) := by
  rw [F.step_tensorObj]
  refine Submodule.mem_iSup_of_mem i (Submodule.apply_mem_map₂ _ hm ?_)
  rwa [add_sub_cancel_left]

/-- The step `a` of the tensor unit, as an ideal of `k`. -/
private noncomputable def unitStep (a : ℤ) : Ideal k := F.step (𝟙_ (FGComoduleCat.{u, v, u} k H)) a

private theorem unitStep_eq_iSup_mul (a : ℤ) :
    F.unitStep a = ⨆ i, F.unitStep i * F.unitStep (a - i) := by
  have h := F.map_step_of_epi (λ_ (𝟙_ (FGComoduleCat.{u, v, u} k H))).hom a
  rw [FGComoduleCat.leftUnitor_hom_toLinearMap, F.step_tensorObj, Submodule.map_iSup] at h
  refine h.symm.trans (iSup_congr fun i ↦ ?_)
  -- The left unitor of `k ⊗ k` is the multiplication of `k`.
  have hmul : (TensorProduct.mk k k k).compr₂ (TensorProduct.lid k k).toLinearMap =
      LinearMap.mul k k := LinearMap.ext₂ fun x y ↦ by simp
  rw [Submodule.map_map₂, Submodule.mul_eq_map₂]
  exact congrArg (Submodule.map₂ · (F.unitStep i) (F.unitStep (a - i))) hmul

/-- **The filtration of the tensor unit.** It is everything up to the step `0` and zero after it. -/
@[simp]
theorem step_tensorUnit (a : ℤ) :
    F.step (𝟙_ (FGComoduleCat.{u, v, u} k H)) a = if a ≤ 0 then ⊤ else ⊥ := by
  have hanti : Antitone F.unitStep := F.step_antitone _
  -- Let `j` be the last step that contains `1`. Then a step `b` is `k` if `b ≤ j`, and zero if not.
  obtain ⟨j, hj⟩ := exists_hasFiltrationJump (v := (1 : k)) hanti (F.iSup_step _) (F.iInf_step _)
    one_ne_zero
  have hstep (b : ℤ) : F.unitStep b = if b ≤ j then ⊤ else ⊥ := by
    split_ifs with hb
    · exact (Ideal.eq_top_iff_one _).mpr ((hj.mem_iff hanti).mpr hb)
    · exact (eq_bot_or_eq_top _).resolve_right fun h ↦
        hb ((hj.mem_iff hanti).mp (h ▸ Submodule.mem_top))
  -- The step `2 * j` contains the product of the step `j` with itself, so `2 * j ≤ j`.
  have hj0 : j ≤ 0 := by
    have h : (1 : k) * 1 ∈ F.unitStep (2 * j) := by
      rw [F.unitStep_eq_iSup_mul]
      refine Submodule.mem_iSup_of_mem j (Ideal.mul_mem_mul hj.mem ?_)
      rw [two_mul, add_sub_cancel_right]
      exact hj.mem
    rw [mul_one, hj.mem_iff hanti] at h
    omega
  -- If `j < 0`, then `i ≤ j` and `j - i ≤ j` never both hold, so the step `j` would be zero.
  have h0j : 0 ≤ j := by
    by_contra! hlt
    have h : F.unitStep j = ⊥ := by
      rw [F.unitStep_eq_iSup_mul, iSup_eq_bot]
      intro i
      rcases lt_or_ge j i with hi | hi
      · rw [hstep i, ite_eq_right hi.not_ge, Ideal.bot_mul]
      · rw [hstep (j - i), ite_eq_right (by omega), Ideal.mul_bot]
    exact one_ne_zero ((Submodule.mem_bot k).mp (h ▸ hj.mem))
  obtain rfl := le_antisymm hj0 h0j
  -- The carrier of the tensor unit is `k` by definition, so `unitStep` is the step in the goal.
  exact hstep a

/-- A vector lies in a step of a finite direct sum exactly when all its projections do. -/
@[simp]
theorem mem_step_biproduct_iff {ι : Type*} [Finite ι] {M : ι → FGComoduleCat.{u, v, u} k H}
    {a : ℤ} {x : ↥(⨁ M)} :
    x ∈ F.step (⨁ M) a ↔ ∀ i, biproduct.π M i x ∈ F.step (M i) a := by
  constructor
  · exact fun hx i ↦ F.map_mem_step (biproduct.π M i) hx
  · intro hx
    let := Fintype.ofFinite ι
    have hxSum : x = ∑ i, biproduct.ι M i (biproduct.π M i x) := by
      -- Forgetting the coaction preserves the carrier by definition.
      simpa only [FGComoduleCat.forget₂_moduleCat_map_apply] using!
        ((forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)).sum_map_ι_map_π_apply M x).symm
    rw [hxSum]
    exact Submodule.sum_mem _ fun i _ ↦ F.map_mem_step (biproduct.ι M i) (hx i)

attribute [local instance] Comodule.Prod

/-- Each step on the concrete product of two comodules is the product of their steps. -/
@[simp]
theorem step_prod (M N : FGComoduleCat.{u, v, u} k H) (a : ℤ) :
    F.step (FGComoduleCat.of (R := k) (C := H) (M × N)) a = (F.step M a).prod (F.step N a) := by
  -- The bundled morphisms below have the given comodule maps as their underlying maps.
  apply le_antisymm
  · rw [LinearMap.prod_eq_inf_comap, ← Comodule.prodFst_toLinearMap (C := H),
      ← Comodule.prodSnd_toLinearMap (C := H)]
    exact le_inf
      ((F.isStrict (FGComoduleCat.ofHom (Comodule.prodFst (M := M) (N := N)))).le_comap a)
      ((F.isStrict (FGComoduleCat.ofHom (Comodule.prodSnd (M := M) (N := N)))).le_comap a)
  · rw [LinearMap.prod_eq_sup_map, ← Comodule.prodInl_toLinearMap (C := H),
      ← Comodule.prodInr_toLinearMap (C := H)]
    refine sup_le (Submodule.map_le_iff_le_comap.mpr ?_) (Submodule.map_le_iff_le_comap.mpr ?_)
    · exact (F.isStrict (FGComoduleCat.ofHom (Comodule.prodInl (M := M) (N := N)))).le_comap a
    · exact (F.isStrict (FGComoduleCat.ofHom (Comodule.prodInr (M := M) (N := N)))).le_comap a

end TensorFiltration

end TauCeti
