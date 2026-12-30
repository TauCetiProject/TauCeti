/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu

Adapted from Fedor Popov and Leonardo Rastelli's Lean_VOA project (Apache-2.0),
via jcguu95/Lean_VOA, commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Preserves the source project's disclosure of Claude assistance.
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.Restrict
public import Mathlib.Order.RelClasses

/-!
# Binary products of weak modules

Every integer mode acts coordinatewise. Projections, inclusions, pairing and copairing
exhibit the same carrier as a product and coproduct of native all-mode morphisms.
The genuine all-mode stable submodule order satisfies both chain conditions when
each factor does, using first-axis intersection and second-projection image.
No conformal grading, nonzero carrier or spectral closure assumption is needed.

The product and comparable-submodule argument follow Popov and Rastelli,
`WeakModuleProduct.lean` at the maintained source revision cited above.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark, Codex, and Claude;
the Claude disclosure is retained from the original source.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator
open VertexCoefficientComparison

variable {R V M N P : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {A : FormalVertexAxioms R V}

private def productCoefficients (B : A.WeakModule M) (C : A.WeakModule N) :
    StateCoefficients R V (M × N) where
  toFun a j := (B.field.toVertexExponentCoefficients a j).prodMap
    (C.field.toVertexExponentCoefficients a j)
  map_add' a b := by
    ext j x <;> simp [LinearMap.prodMap_apply]
  map_smul' c a := by
    ext j x <;> simp [LinearMap.prodMap_apply]

private theorem productCoefficients_regular (B : A.WeakModule M) (C : A.WeakModule N) :
    IsRegular (productCoefficients B C) := by
  rw [VertexCoefficientComparison.isRegular_iff]
  intro a x
  obtain ⟨K, hK⟩ := (VertexCoefficientComparison.isRegular_iff _).mp
    B.field.toVertexExponentCoefficients_isRegular a x.1
  obtain ⟨L, hL⟩ := (VertexCoefficientComparison.isRegular_iff _).mp
    C.field.toVertexExponentCoefficients_isRegular a x.2
  refine ⟨max K L, fun n hn ↦ ?_⟩
  change (B.field.toVertexExponentCoefficients a (-n - 1) x.1,
    C.field.toVertexExponentCoefficients a (-n - 1) x.2) = 0
  rw [hK n ((le_max_left _ _).trans hn), hL n ((le_max_right _ _).trans hn)]
  rfl

private def productField (B : A.WeakModule M) (C : A.WeakModule N) :
    V →ₗ[R] VertexOperator R (M × N) :=
  toNativeFields _ (productCoefficients_regular B C)

@[simp]
private theorem productField_mode (B : A.WeakModule M) (C : A.WeakModule N)
    (a : V) (n : ℤ) (x : M × N) :
    ((productField B C a)[[n]]) x = (((B.field a)[[n]]) x.1, ((C.field a)[[n]]) x.2) := by
  rw [productField, ncoeff_toNativeFields]
  change ((B.field.toVertexExponentCoefficients a (-n - 1)) x.1,
    (C.field.toVertexExponentCoefficients a (-n - 1)) x.2) = _
  rw [LinearMap.toVertexExponentCoefficients_apply, LinearMap.toVertexExponentCoefficients_apply]
  simp only [VertexOperator.ncoeff_apply]

/-- The product weak module, with all modes acting coordinatewise. -/
def prod (B : A.WeakModule M) (C : A.WeakModule N) : A.WeakModule (M × N) where
  field := productField B C
  field_vacuum := by
    refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun x ↦ ?_
    by_cases hn : n = -1 <;> simp [productField_mode, VertexOperator.ncoeff_idField, hn]
  jacobi a b x m n r := by
    have hL := (A.field a).hasFiniteSupport_jacobi_lhs (productField B C) b x m n r
    have hR := VertexOperator.hasFiniteSupport_jacobi_rhs (productField B C) a b x m n r
    apply Prod.ext
    · change (LinearMap.fst R M N) _ = (LinearMap.fst R M N) _
      rw [map_finsum (LinearMap.fst R M N) hL, map_finsum (LinearMap.fst R M N) hR]
      simpa only [map_zsmul, map_sub, productField_mode, LinearMap.fst_apply] using
        B.jacobi a b x.1 m n r
    · change (LinearMap.snd R M N) _ = (LinearMap.snd R M N) _
      rw [map_finsum (LinearMap.snd R M N) hL, map_finsum (LinearMap.snd R M N) hR]
      simpa only [map_zsmul, map_sub, productField_mode, LinearMap.snd_apply] using
        C.jacobi a b x.2 m n r

/-- Every mode of the product acts coordinatewise. -/
@[simp]
theorem prod_mode (B : A.WeakModule M) (C : A.WeakModule N) (a : V) (n : ℤ) (x : M × N) :
    (((B.prod C).field a)[[n]]) x = (((B.field a)[[n]]) x.1, ((C.field a)[[n]]) x.2) := by
  exact productField_mode B C a n x

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- The first projection intertwines every integer mode. -/
def fst (B : A.WeakModule M) (C : A.WeakModule N) : Hom (B.prod C) B :=
  ⟨LinearMap.fst R M N, fun a n x ↦ by simp⟩

/-- The second projection intertwines every integer mode. -/
def snd (B : A.WeakModule M) (C : A.WeakModule N) : Hom (B.prod C) C :=
  ⟨LinearMap.snd R M N, fun a n x ↦ by simp⟩

/-- The first-axis inclusion intertwines every integer mode. -/
def inl (B : A.WeakModule M) (C : A.WeakModule N) : Hom B (B.prod C) :=
  ⟨LinearMap.inl R M N, fun a n x ↦ by simp [LinearMap.inl_apply]⟩

/-- The second-axis inclusion intertwines every integer mode. -/
def inr (B : A.WeakModule M) (C : A.WeakModule N) : Hom C (B.prod C) :=
  ⟨LinearMap.inr R M N, fun a n x ↦ by simp [LinearMap.inr_apply]⟩

/-- The first projection acts by the first coordinate. -/
@[simp]
theorem fst_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M × N) :
    fst B C x = x.1 := by rfl

/-- The second projection acts by the second coordinate. -/
@[simp]
theorem snd_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M × N) :
    snd B C x = x.2 := by rfl

/-- The first inclusion embeds onto the first axis. -/
@[simp]
theorem inl_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : M) :
    inl B C x = (x, 0) := by rfl

/-- The second inclusion embeds onto the second axis. -/
@[simp]
theorem inr_apply (B : A.WeakModule M) (C : A.WeakModule N) (x : N) :
    inr B C x = (0, x) := by rfl

/-- The first projection retracts the first-axis inclusion. -/
@[simp]
theorem fst_inl (B : A.WeakModule M) (C : A.WeakModule N) :
    (fst B C).comp (inl B C) = Hom.id B :=
  by
  apply Hom.ext
  intro x
  simp [comp_apply, id_apply]

/-- The second projection retracts the second-axis inclusion. -/
@[simp]
theorem snd_inr (B : A.WeakModule M) (C : A.WeakModule N) :
    (snd B C).comp (inr B C) = Hom.id C :=
  by
  apply Hom.ext
  intro x
  simp [comp_apply, id_apply]

/-- Pair two all-mode morphisms into the coordinate product. -/
def pair (f : Hom D B) (g : Hom D C) : Hom D (B.prod C) :=
  ⟨f.toLinearMap.prod g.toLinearMap, fun a n x ↦ by
    change (f (((D.field a)[[n]]) x), g (((D.field a)[[n]]) x)) =
      (((B.prod C).field a)[[n]]) (f x, g x)
    simp⟩

/-- Sum two all-mode morphisms out of the coordinate product. -/
def copair (f : Hom B D) (g : Hom C D) : Hom (B.prod C) D :=
  ⟨f.toLinearMap.coprod g.toLinearMap, fun a n x ↦ by
    change f ((((B.prod C).field a)[[n]]) x).1 + g ((((B.prod C).field a)[[n]]) x).2 =
      ((D.field a)[[n]]) (f x.1 + g x.2)
    simp⟩

/-- Pairing evaluates the two components on the same vector. -/
@[simp]
theorem pair_apply (f : Hom D B) (g : Hom D C) (x : P) :
    pair f g x = (f x, g x) := by rfl

/-- Copairing sums the two components on the two coordinates. -/
@[simp]
theorem copair_apply (f : Hom B D) (g : Hom C D) (x : M × N) :
    copair f g x = f x.1 + g x.2 := by rfl

/-- The first projection of a pairing is its first component. -/
@[simp] theorem fst_pair (f : Hom D B) (g : Hom D C) : (fst B C).comp (pair f g) = f :=
  by
  apply Hom.ext
  intro x
  simp [comp_apply]

/-- The second projection of a pairing is its second component. -/
@[simp] theorem snd_pair (f : Hom D B) (g : Hom D C) : (snd B C).comp (pair f g) = g :=
  by
  apply Hom.ext
  intro x
  simp [comp_apply]

/-- An all-mode morphism into the product is determined by its two projections. -/
theorem pair_unique (f : Hom D B) (g : Hom D C) (h : Hom D (B.prod C))
    (hf : (fst B C).comp h = f) (hg : (snd B C).comp h = g) : h = pair f g := by
  apply Hom.ext
  intro x
  apply Prod.ext
  · simpa [comp_apply] using DFunLike.congr_fun hf x
  · simpa [comp_apply] using DFunLike.congr_fun hg x

/-- A copairing restricts to its first component on the first axis. -/
@[simp] theorem copair_inl (f : Hom B D) (g : Hom C D) : (copair f g).comp (inl B C) = f := by
  apply Hom.ext
  intro x
  simp [comp_apply]

/-- A copairing restricts to its second component on the second axis. -/
@[simp] theorem copair_inr (f : Hom B D) (g : Hom C D) : (copair f g).comp (inr B C) = g := by
  apply Hom.ext
  intro x
  simp [comp_apply]

/-- An all-mode morphism from the product is determined by its two axis restrictions. -/
theorem copair_unique (f : Hom B D) (g : Hom C D) (h : Hom (B.prod C) D)
    (hf : h.comp (inl B C) = f) (hg : h.comp (inr B C) = g) : h = copair f g := by
  apply Hom.ext
  intro x
  have hx : (x.1, (0 : N)) + ((0 : M), x.2) = x := by ext <;> simp
  change h x = f x.1 + g x.2
  have hf' : h (x.1, 0) = f x.1 := by simpa [comp_apply] using DFunLike.congr_fun hf x.1
  have hg' : h (0, x.2) = g x.2 := by simpa [comp_apply] using DFunLike.congr_fun hg x.2
  rw [← hf', ← hg']
  rw [← map_add, hx]

end Hom

/-- The genuine submodules stable under every integer mode of every state.
The order is inherited from the underlying linear submodule lattice. -/
abbrev StableSubmodule (B : A.WeakModule M) := {p : Submodule R M // B.IsStable p}

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N}

/-- The inverse image of an all-mode stable submodule is all-mode stable. -/
def stableComap (f : Hom B C) (q : StableSubmodule C) : StableSubmodule B :=
  ⟨q.val.comap f.toLinearMap, (B.isStable_iff _).2 fun a n x hx ↦ by
    change f (((B.field a)[[n]]) x) ∈ q.val
    rw [map_ncoeff_field_apply]
    exact (C.isStable_iff _).1 q.property a n (f x) hx⟩

/-- The image of an all-mode stable submodule is all-mode stable. -/
def stableMap (f : Hom B C) (p : StableSubmodule B) : StableSubmodule C :=
  ⟨p.val.map f.toLinearMap, (C.isStable_iff _).2 <| by
    rintro a n _ ⟨x, hx, rfl⟩
    exact ⟨_, (B.isStable_iff _).1 p.property a n x hx, f.map_ncoeff_field_apply a n x⟩⟩

end Hom

/-- Comparable stable submodules of the product are separated by intersection
with the first axis and image under the second projection. -/
theorem prod_submodule_eq_of_le (B : A.WeakModule M) (C : A.WeakModule N)
    {p q : StableSubmodule (B.prod C)} (hpq : p ≤ q)
    (h₁ : (Hom.inl B C).stableComap p = (Hom.inl B C).stableComap q)
    (h₂ : (Hom.snd B C).stableMap p = (Hom.snd B C).stableMap q) : p = q := by
  apply Subtype.ext
  apply le_antisymm (show p.val ≤ q.val from hpq)
  intro x hx
  have hs : x.2 ∈ ((Hom.snd B C).stableMap p).val := by
    rw [h₂]
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hs
  change y.2 = x.2 at he
  have hxy : x - y ∈ q.val := q.val.sub_mem hx (hpq hy)
  have hs0 : x.2 - y.2 = 0 := by rw [he, sub_self]
  have hi : (x.1 - y.1, (0 : N)) ∈ q.val := by
    simpa only [Prod.sub_def, hs0] using hxy
  have hp : x.1 - y.1 ∈ ((Hom.inl B C).stableComap p).val := by
    rw [h₁]
    exact hi
  have hp' : (x.1 - y.1, (0 : N)) ∈ p.val := hp
  have hsum : (x.1 - y.1, (0 : N)) + y = x := by
    apply Prod.ext <;> simp [he]
  rw [← hsum]
  exact p.val.add_mem hp' hy

/-- The axis-intersection/projection-image map strictly preserves the stable
submodule order. It need not be injective on incomparable submodules. -/
theorem prod_submodule_strictMono (B : A.WeakModule M) (C : A.WeakModule N) :
    StrictMono (fun p : StableSubmodule (B.prod C) ↦
      ((Hom.inl B C).stableComap p, (Hom.snd B C).stableMap p)) := by
  intro p q h
  apply lt_iff_le_and_ne.mpr
  refine ⟨⟨Submodule.comap_mono h.le,
    Submodule.map_mono h.le⟩, ?_⟩
  intro he
  exact h.ne (prod_submodule_eq_of_le B C h.le
    (congrArg Prod.fst he) (congrArg Prod.snd he))

/-- The descending chain condition for genuine stable submodules is preserved
by the binary product, including zero factors. -/
theorem wellFoundedLT_prod (B : A.WeakModule M) (C : A.WeakModule N)
    [WellFoundedLT (StableSubmodule B)] [WellFoundedLT (StableSubmodule C)] :
    WellFoundedLT (StableSubmodule (B.prod C)) :=
  (prod_submodule_strictMono B C).wellFoundedLT

/-- The ascending chain condition for genuine stable submodules is preserved
by the binary product, including zero factors. -/
theorem wellFoundedGT_prod (B : A.WeakModule M) (C : A.WeakModule N)
    [WellFoundedGT (StableSubmodule B)] [WellFoundedGT (StableSubmodule C)] :
    WellFoundedGT (StableSubmodule (B.prod C)) :=
  (prod_submodule_strictMono B C).wellFoundedGT

/-- Finite length means both actual chain conditions on all-mode stable submodules. -/
def HasFiniteLength (B : A.WeakModule M) : Prop :=
  WellFoundedLT (StableSubmodule B) ∧ WellFoundedGT (StableSubmodule B)

/-- Binary products preserve finite length for the genuine stable submodule lattice. -/
theorem HasFiniteLength.prod (B : A.WeakModule M) (C : A.WeakModule N)
    (hB : B.HasFiniteLength) (hC : C.HasFiniteLength) : (B.prod C).HasFiniteLength := by
  let : WellFoundedLT (StableSubmodule B) := hB.1
  let : WellFoundedGT (StableSubmodule B) := hB.2
  let : WellFoundedLT (StableSubmodule C) := hC.1
  let : WellFoundedGT (StableSubmodule C) := hC.2
  exact ⟨wellFoundedLT_prod B C, wellFoundedGT_prod B C⟩

end TauCeti.FormalVertexAxioms.WeakModule
