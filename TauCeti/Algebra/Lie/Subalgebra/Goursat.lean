/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graph
import TauCeti.Algebra.Lie.Basic

/-!
# Goursat's dichotomy for two Lie algebras

A Lie subalgebra projecting onto both factors of a product is the whole product or the
graph of a surjective Lie homomorphism when the second factor has only trivial ideals.
If both factors have only trivial ideals, every proper subdirect product is the graph of a
Lie equivalence. The asymmetric version also applies when the first factor is itself a product.

This is the two-factor Lie algebra argument used in Lawrence and Venkatesh,
*Diophantine problems and p-adic period mappings*, §2.7, preceding Lemma 2.12.
-/

public section

namespace LieSubalgebra

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- A surjective first projection parametrizes a subalgebra whose second coordinate
is prescribed by a Lie homomorphism. -/
private theorem eq_graph_of_fst_surjective (S : LieSubalgebra R (L₁ × L₂))
    (p₁ : Function.Surjective (fun x : S ↦ x.val.1)) (f : L₁ →ₗ⁅R⁆ L₂)
    (hcoord : ∀ x : S, f x.val.1 = x.val.2) : S = f.graph := by
  have hparam : ⇑S.incl = (LieHom.id.prod f) ∘ (fun x : S ↦ x.val.1) := by
    funext x
    simp only [LieSubalgebra.coe_incl, Function.comp_apply, LieHom.prod_apply, LieHom.id_apply,
      hcoord]
  apply SetLike.coe_injective
  calc
    (S : Set (L₁ × L₂)) = Set.range S.incl := by rw [← LieHom.coe_range, S.incl_range]
    _ = Set.range (LieHom.id.prod f) := by rw [hparam, p₁.range_comp]
    _ = f.graph := by rw [f.graph_eq_range_prod, LieHom.coe_range]

/-- If the second map sends the first kernel onto the second factor, the product
of the maps is onto. -/
private theorem range_prod_eq_top_of_ker_map_eq_top {D : Type*} [LieRing D] [LieAlgebra R D]
    (f : D →ₗ⁅R⁆ L₁) (g : D →ₗ⁅R⁆ L₂) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : f.ker.map g = ⊤) :
    LinearMap.range (f.toLinearMap.prod g.toLinearMap) = ⊤ := by
  have hmap := congrArg LieSubmodule.toSubmodule h
  rw [LieIdeal.coe_map_of_surjective hg, LieHom.ker_toSubmodule, LieSubmodule.top_toSubmodule]
    at hmap
  have hker := congrArg (Submodule.comap g.toLinearMap) hmap
  rw [Submodule.comap_map_eq, Submodule.comap_top] at hker
  rw [LinearMap.range_prod_eq hker, LinearMap.range_eq_top.mpr hf, LinearMap.range_eq_top.mpr hg,
    Submodule.prod_top]

/-- If the second factor has only trivial ideals, a Lie subalgebra projecting onto both
factors is the full product or the graph of a surjective Lie homomorphism. -/
theorem eq_top_or_exists_surjective_lieHom_graph (S : LieSubalgebra R (L₁ × L₂))
    (h₂ : ∀ I : LieIdeal R L₂, I = ⊥ ∨ I = ⊤)
    (p₁ : Function.Surjective (fun x : S => x.val.1))
    (p₂ : Function.Surjective (fun x : S => x.val.2)) :
    S = ⊤ ∨ ∃ f : L₁ →ₗ⁅R⁆ L₂, Function.Surjective f ∧ S = f.graph := by
  let fst := (LieHom.fst R L₁ L₂).comp S.incl
  let snd := (LieHom.snd R L₁ L₂).comp S.incl
  have hfst (x : S) : fst x = x.val.1 := by
    simp only [fst, LieHom.comp_apply, LieSubalgebra.coe_incl, LieHom.fst_apply]
  have hsnd (x : S) : snd x = x.val.2 := by
    simp only [snd, LieHom.comp_apply, LieSubalgebra.coe_incl, LieHom.snd_apply]
  have h₁surj : Function.Surjective fst := by simpa only [Function.Surjective, hfst] using p₁
  have h₂surj : Function.Surjective snd := by simpa only [Function.Surjective, hsnd] using p₂
  rcases h₂ (fst.ker.map snd) with hzero | hfull
  · have hinj : Function.Injective fst := by
      apply fst.ker_eq_bot.mp
      apply _root_.eq_bot_iff.mpr
      intro x hx
      apply (LieSubmodule.mem_bot _).2
      apply Subtype.ext
      exact Prod.ext ((hfst x).symm.trans (fst.mem_ker.mp hx))
        ((hsnd x).symm.trans (snd.mem_ker.mp (LieIdeal.map_eq_bot_iff.mp hzero hx)))
    let e := LieEquiv.ofBijective fst ⟨hinj, h₁surj⟩
    have he (x : S) : e x = x.val.1 :=
      (LieEquiv.ofBijective_apply fst _ x).trans (hfst x)
    let f := snd.comp e.symm.toLieHom
    have hcoord (x : S) : f x.val.1 = x.val.2 := by
      rw [← he x]
      simpa only [f, LieHom.comp_apply, LieEquiv.coe_toLieHom, e.symm_apply_apply] using hsnd x
    exact Or.inr ⟨f, h₂surj.comp e.symm.surjective, eq_graph_of_fst_surjective S p₁ f hcoord⟩
  · left
    have hprod : S.incl.toLinearMap = fst.toLinearMap.prod snd.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact Prod.ext (hfst x).symm (hsnd x).symm
    apply LieSubalgebra.toSubmodule_injective
    calc
      S.toSubmodule = LinearMap.range S.incl.toLinearMap := by
        rw [← LieHom.range_toSubmodule, S.incl_range]
      _ = ⊤ := hprod ▸ range_prod_eq_top_of_ker_map_eq_top fst snd h₁surj h₂surj hfull
      _ = _ := LieSubalgebra.top_toSubmodule.symm

/-- **Two-factor Goursat dichotomy**. If each factor has only trivial Lie ideals, every
Lie subalgebra surjecting onto both factors is the full product or the graph of a Lie
equivalence. In particular this applies to two nonabelian simple Lie algebras over a field. -/
theorem eq_top_or_exists_lieEquiv_graph (S : LieSubalgebra R (L₁ × L₂))
    (h₁ : ∀ I : LieIdeal R L₁, I = ⊥ ∨ I = ⊤)
    (h₂ : ∀ I : LieIdeal R L₂, I = ⊥ ∨ I = ⊤)
    (p₁ : Function.Surjective (fun x : S => x.val.1))
    (p₂ : Function.Surjective (fun x : S => x.val.2)) :
    S = ⊤ ∨ ∃ e : L₁ ≃ₗ⁅R⁆ L₂, S = e.toLieHom.graph := by
  obtain h | ⟨f, hf, hS⟩ := S.eq_top_or_exists_surjective_lieHom_graph h₂ p₁ p₂
  · exact Or.inl h
  rcases h₁ f.ker with hker | hker
  · let e := LieEquiv.ofBijective f ⟨f.ker_eq_bot.mp hker, hf⟩
    have he : e.toLieHom = f := LieHom.ext fun x ↦ LieEquiv.ofBijective_apply f _ x
    exact Or.inr ⟨e, hS.trans (congrArg LieHom.graph he.symm)⟩
  · have hzero (b : L₂) : b = 0 := by
      obtain ⟨a, rfl⟩ := hf b
      exact f.mem_ker.mp (hker ▸ LieSubmodule.mem_top a)
    left
    rw [hS, eq_top_iff]
    exact fun x _ => (f.mem_graph_iff x).2 ((hzero x.2).trans (hzero _).symm)

end LieSubalgebra
