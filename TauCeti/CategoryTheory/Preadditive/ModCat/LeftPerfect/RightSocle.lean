/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Nakayama
import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

/-!
# T-nilpotence and right modules

A left ideal `I` of a preadditive category `C` is T-nilpotent exactly when every nonzero right
module `N : ModCat Cᵒᵖ` has a nonzero element `x ∈ N(X)` killed by `I`, that is, with
`N(f)(x) = 0` for every arrow `f : X ⟶ Y` in `I`. If `I` is T-nilpotent, pushing a nonzero
element along arrows of `I` for as long as it stays nonzero must stop. Conversely, if an
`I`-sequence `c₀ ⟶ c₁ ⟶ ⋯` has nonzero composites `qₙ : c₀ ⟶ cₙ`, a right ideal `R` of
`Hom(c₀, -)` maximal among those containing no `qₙ` makes `Hom(c₀, -) ⧸ R` a nonzero right module
without nonzero elements killed by `I`.

The radical `J(C)` kills simple right modules, so `J(C)` is T-nilpotent as soon as every nonzero
right module has a simple subobject. This is the T-nilpotence half of the implication from the
right socle condition to left perfectness in Bass's Theorem P.

## Main results

* `TauCeti.LeftMorphismIdeal.IsTNilpotent.exists_ne_zero_forall_map_eq_zero`: over a
  T-nilpotent left ideal `I`, every nonzero right module has a nonzero element killed by `I`, for
  modules in every value universe.
* `TauCeti.LeftMorphismIdeal.isTNilpotent_iff_forall_exists_ne_zero_forall_map_eq_zero`: `I` is
  T-nilpotent iff every nonzero right module `N : ModCat.{v} Cᵒᵖ` has a nonzero element killed by
  `I`, where `v` is the universe of the morphisms of `C`.
* `TauCeti.isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_simple`: if every nonzero right
  module `N : ModCat.{v} Cᵒᵖ` has a simple subobject, then `J(C)` is T-nilpotent.

## References

* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), proof of Theorem 28.4, (f) implies (b), pp. 316–317, and Remark 28.5 (2), for rings and
  `I = J(R)`. Here a nonzero element killed by `I` replaces a simple submodule, which lets the
  argument run for every left ideal.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), Theorem P.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), Theorem 5.4, for covariant functors, applied here to `Cᵒᵖ`.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti

namespace LeftMorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : LeftMorphismIdeal C}

/-- Over a T-nilpotent left ideal `I`, every nonzero right module `N` has a nonzero element `x`
killed by `I`: `N(f)(x) = 0` for every arrow `f` of `I` out of the object of `x`. The module
values may lie in any universe. -/
theorem IsTNilpotent.exists_ne_zero_forall_map_eq_zero (hI : I.IsTNilpotent)
    (N : ModCat.{w} Cᵒᵖ) (hN : ¬ IsZero N) :
    ∃ (X : C) (x : N.obj.obj (op (op X))), x ≠ 0 ∧
      ∀ (Y : C) (f : X ⟶ Y), f ∈ I.hom X Y → N.obj.map f.op.op x = 0 := by
  by_contra! h
  obtain ⟨⟨⟨X⟩⟩, x, hx⟩ := N.exists_ne_zero_of_not_isZero hN
  -- Choose, for every element, an arrow of `I` along which it stays nonzero (if it is nonzero).
  have step (Z : C) (z : N.obj.obj (op (op Z))) :
      ∃ (Y : C) (f : Z ⟶ Y), f ∈ I.hom Z Y ∧ (z ≠ 0 → N.obj.map f.op.op z ≠ 0) := by
    by_cases hz : z = 0
    · exact ⟨Z, 0, (I.hom Z Z).zero_mem, fun h ↦ (h hz).elim⟩
    · obtain ⟨Y, f, hf, hfz⟩ := h Z z hz
      exact ⟨Y, f, hf, fun _ ↦ hfz⟩
  choose d f hf hfz using step
  -- Iterate: the state records the current object and the current nonzero element.
  let s : ℕ → Σ Z : C, N.obj.obj (op (op Z)) := fun n ↦
    Nat.rec ⟨X, x⟩ (fun _ p ↦ ⟨d p.1 p.2, N.obj.map (f p.1 p.2).op.op p.2⟩) n
  -- The chosen arrow out of `s n` ends at `(s (n + 1)).1` by the computation rule of `Nat.rec`.
  let a : ∀ n, (s n).1 ⟶ (s (n + 1)).1 := fun n ↦ f (s n).1 (s n).2
  have key (n : ℕ) : N.obj.map ((Functor.ofSequence a).map (homOfLE (Nat.zero_le n))).op.op x =
      (s n).2 ∧ (s n).2 ≠ 0 := by
    induction n with
    | zero => exact ⟨by simp [s], by simpa [s] using hx⟩
    | succ n ih =>
      refine ⟨?_, hfz _ _ ih.2⟩
      rw [Functor.ofSequence_map_homOfLE_le_succ a (Nat.zero_le n), op_comp, op_comp,
        Functor.map_comp_apply, ih.1]
  obtain ⟨n, hn⟩ := isTNilpotent_iff.1 hI (fun n ↦ (s n).1) a fun n ↦ hf _ _
  have := (key n).1
  rw [hn] at this
  exact (key n).2 (by simpa using this.symm)

/-- The key step of the converse: let `R` be a submodule of `Hom(c 0, -)` maximal among those
containing none of the composites `q n : c 0 ⟶ c n` of an `I`-sequence. Then every `p ∉ R` is moved
out of `R` by some arrow of `I`: otherwise `R + p C` contains some `q n`, and then
`q (n + 1) = q n ≫ f n` lies in `R`. -/
private theorem not_forall_map_mem_of_maximal {c : ℕ → C} {f : ∀ i, c i ⟶ c (i + 1)}
    (hf : ∀ i, f i ∈ I.hom (c i) (c (i + 1)))
    {R : ModCat.Submodule ((ModCat.yoneda Cᵒᵖ).obj (op (c 0)))}
    (hR : Maximal (fun R : ModCat.Submodule ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))) ↦
      ∀ n, ((Functor.ofSequence f).map (homOfLE (Nat.zero_le n))).op ∉
        R.carrier (op (op (c n)))) R)
    {X : C} {p : ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))).obj.obj (op (op X))}
    (hp : p ∉ R.carrier (op (op X)))
    (hkill : ∀ (Y : C) (k : X ⟶ Y), k ∈ I.hom X Y →
      ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))).obj.map k.op.op p ∈ R.carrier (op (op Y))) :
    False := by
  let q (n : ℕ) : c 0 ⟶ c n := (Functor.ofSequence f).map (homOfLE (Nat.zero_le n))
  have hq_succ (n : ℕ) : q (n + 1) = q n ≫ f n :=
    Functor.ofSequence_map_homOfLE_le_succ f (Nat.zero_le n)
  -- By definition of the preadditive Yoneda embedding, `g : Y ⟶ Z` acts on `Hom(c 0, -)` by
  -- precomposing `g.op`.
  have hP {Y Z : C} (g : Y ⟶ Z) (x : op Y ⟶ op (c 0)) :
      ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))).obj.map g.op.op x = (x.unop ≫ g).op :=
    rfl
  have hlt : R < R ⊔ ModCat.Submodule.spanSingleton p :=
    left_lt_sup.2 fun hle ↦ hp (ModCat.Submodule.spanSingleton_le_iff.1 hle)
  obtain ⟨n, hn⟩ : ∃ n, (q n).op ∈ (R ⊔ ModCat.Submodule.spanSingleton p).carrier _ := by
    by_contra! hnot
    exact hlt.ne (hR.eq_of_le hnot hlt.le)
  obtain ⟨r, hr, t, ht, hrt⟩ := ModCat.Submodule.mem_sup.1 hn
  obtain ⟨g, rfl⟩ := ModCat.Submodule.mem_spanSingleton.1 ht
  have hk : g ≫ (f n).op.op = (g.unop.unop ≫ f n).op.op := by simp
  -- `q (n + 1)` is `f n` acting on `q n = r + g · p`, and both summands lie in `R`.
  have hqn :
      (q (n + 1)).op = ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))).obj.map (f n).op.op (q n).op := by
    rw [hP, Quiver.Hom.unop_op, hq_succ]
  have hmem : ((ModCat.yoneda Cᵒᵖ).obj (op (c 0))).obj.map (f n).op.op (q n).op ∈
      R.carrier (op (op (c (n + 1)))) := by
    rw [← hrt, map_add, ← Functor.map_comp_apply, hk]
    exact add_mem (R.map_mem _ hr) (hkill _ _ (I.comp_mem _ (hf n)))
  exact hR.prop (n + 1) (hqn ▸ hmem)

/-- **T-nilpotence through right modules.** A left ideal `I` is T-nilpotent if and only if every
nonzero right module `N : ModCat.{v} Cᵒᵖ` has a nonzero element `x` killed by `I`, where `v` is
the universe of the morphisms of `C`. The forward implication holds for modules in every value
universe (`TauCeti.LeftMorphismIdeal.IsTNilpotent.exists_ne_zero_forall_map_eq_zero`). -/
theorem isTNilpotent_iff_forall_exists_ne_zero_forall_map_eq_zero :
    I.IsTNilpotent ↔ ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N →
      ∃ (X : C) (x : N.obj.obj (op (op X))), x ≠ 0 ∧
        ∀ (Y : C) (f : X ⟶ Y), f ∈ I.hom X Y → N.obj.map f.op.op x = 0 := by
  refine ⟨fun hI N hN ↦ hI.exists_ne_zero_forall_map_eq_zero N hN, fun h ↦ ?_⟩
  rw [isTNilpotent_iff]
  intro c f hf
  by_contra! hq
  -- A submodule `R` of `P = Hom(c 0, -)` maximal among those containing none of the composites
  -- `q n : c 0 ⟶ c n`, all of which are nonzero.
  let P : ModCat.{v} Cᵒᵖ := (ModCat.yoneda Cᵒᵖ).obj (op (c 0))
  let q (n : ℕ) : c 0 ⟶ c n := (Functor.ofSequence f).map (homOfLE (Nat.zero_le n))
  let S : Set (ModCat.Submodule P) := {R | ∀ n, (q n).op ∉ R.carrier (op (op (c n)))}
  have hbot : ⊥ ∈ S := fun n hn ↦ hq n <| by
    have h0 : (q n).op = 0 := AddSubgroup.mem_bot.1 hn
    simpa using congrArg Quiver.Hom.unop h0
  obtain ⟨R, -, hR⟩ := zorn_le_nonempty₀ S (fun T hTS hT R₀ hR₀ ↦ ⟨sSup T, fun n hn ↦ by
    obtain ⟨R₁, hR₁, hn⟩ :=
      (ModCat.Submodule.mem_sSup_of_directedOn ⟨R₀, hR₀⟩ hT.directedOn).1 hn
    exact hTS hR₁ n hn, fun _ ↦ le_sSup⟩) ⊥ hbot
  -- The quotient `Q = P ⧸ R`, with the exact sequence `R ⟶ P ⟶ Q ⟶ 0` evaluated at each object.
  let E : ShortComplex (ModCat.{v} Cᵒᵖ) := ShortComplex.mk R.ι (cokernel.π R.ι) (by simp)
  have hE : E.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  let ev (Y : C) := (additiveFunctor Cᵒᵖᵒᵖ AddCommGrpCat.{v}).ι ⋙
    (evaluation Cᵒᵖᵒᵖ AddCommGrpCat.{v}).obj (op (op Y))
  have hex (Y : C) :
      Function.Exact (R.ι.hom.app (op (op Y))) ((cokernel.π R.ι).hom.app (op (op Y))) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (hE.map_of_exact (ev Y)).exact
  -- An element of `P` maps to zero in `Q` exactly when it lies in `R`.
  have hker {Y : C} (x : P.obj.obj (op (op Y))) :
      (cokernel.π R.ι).hom.app _ x = 0 ↔ x ∈ R.carrier (op (op Y)) := by
    rw [hex Y x, Set.mem_range, ← ModCat.Submodule.mem_range, ModCat.Submodule.range_ι]
  -- `Q` is nonzero since `q 0 = 𝟙 (c 0)` is not in `R`, so it has a nonzero element killed by `I`.
  have hQ : ¬ IsZero (cokernel R.ι) := fun hz ↦ hR.prop 0 <| (hker (q 0).op).1 <|
    (AddCommGrpCat.subsingleton_of_isZero ((ev (c 0)).map_isZero hz)).elim _ _
  obtain ⟨X, x, hx0, hx⟩ := h _ hQ
  obtain ⟨p, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 (hE.map_of_exact (ev X)).epi_g x
  refine not_forall_map_mem_of_maximal hf hR (fun hp ↦ hx0 ((hker p).2 hp)) fun Y k hk ↦ ?_
  rw [← hker, NatTrans.naturality_apply]
  exact hx Y k hk

end LeftMorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **The right socle condition forces T-nilpotence of the radical.** If every nonzero right
module `N : ModCat.{v} Cᵒᵖ` has a simple subobject, where `v` is the universe of the morphisms of
`C`, then the radical `J(C)` is T-nilpotent. -/
theorem isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_simple
    (h : ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N → ∃ S : Subobject N, Simple (S : ModCat.{v} Cᵒᵖ)) :
    (jacobsonRadicalIdeal C).toLeftMorphismIdeal.IsTNilpotent := by
  refine LeftMorphismIdeal.isTNilpotent_iff_forall_exists_ne_zero_forall_map_eq_zero.2 fun N hN ↦ ?_
  obtain ⟨S, hS⟩ := h N hN
  obtain ⟨⟨⟨X⟩⟩, y, hy⟩ := (S : ModCat.{v} Cᵒᵖ).exists_ne_zero_of_not_isZero (Simple.not_isZero _)
  -- The arrow of a subobject is injective at each object.
  have hinj : Function.Injective (S.arrow.hom.app (op (op X))) :=
    (AddCommGrpCat.mono_iff_injective _).1 <| Functor.map_mono
      ((additiveFunctor Cᵒᵖᵒᵖ AddCommGrpCat.{v}).ι ⋙
        (evaluation Cᵒᵖᵒᵖ AddCommGrpCat.{v}).obj (op (op X))) S.arrow
  refine ⟨X, S.arrow.hom.app _ y, fun h0 ↦ hy (hinj (by simpa using h0)), fun Y f hf ↦ ?_⟩
  -- `J(Cᵒᵖ)` kills the simple module `S`, and `f.op` lies in `J(Cᵒᵖ)`.
  have hS0 := (LeftMorphismIdeal.smul_eq_bot_iff _ _).1
    (ModCat.jacobson_smul_eq_bot_of_simple (S : ModCat.{v} Cᵒᵖ)) (X := op (op Y)) (Y := op (op X))
    f.op.op (by simpa [mem_jacobsonRadical_iff_unop] using hf)
  rw [← NatTrans.naturality_apply]
  simp [hS0]

end TauCeti
