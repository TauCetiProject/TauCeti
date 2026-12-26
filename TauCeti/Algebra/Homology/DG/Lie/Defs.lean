/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedFunLike
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.CharP.Invertible
public import TauCeti.Algebra.Module.GradedModule.Trivial
import Mathlib.Tactic.Abel

/-!
# Koszul-signed differential graded Lie algebras

A signed bracket is a bilinear map on a module equipped with a family of submodules
`ℒ : ℤ → Submodule R L`. That family is *not* required to be a direct-sum decomposition:
the axioms here constrain only elements lying in some `ℒ p`, so for the degenerate family
`ℒ = ⊥` every bilinear map satisfies them. Only the two cycle lemmas below need
`DirectSum.Decomposition ℒ`. With that decomposition and with `2` and `3` invertible in `R`,
these are the graded Lie algebras in the usual sense. In characteristics `2` and `3` the usual
definition also requires even self-brackets and odd triple self-brackets to vanish, which these
axioms do not imply. Antisymmetry has the Koszul sign, so an odd element can have a nonzero
self-bracket. The graded Jacobi identity says that bracketing with a homogeneous element is
a signed derivation. A differential graded Lie algebra has a differential of homological
degree `-1`, with the signed Leibniz rule for the bracket.

Mathlib's ordinary Lie algebra, with the trivial grading and zero differential,
is an example. We retain its bilinear bracket rather than asserting an ordinary
`LieRing` instance on every signed algebra. The axioms carry no characteristic
hypothesis. The sign laws themselves are characteristic-free: an even self-bracket
is its own negative, an even triple self-bracket already vanishes, and every
triple self-bracket is killed by `3`. Inverting `2` and `3` turns the first and
the last of these into vanishing statements.

## References

* D. Quillen, *Rational homotopy theory*, Part I.
* Y. Félix, S. Halperin and J.-C. Thomas, *Rational homotopy theory*, §21.
-/

public section

namespace TauCeti

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A bilinear Koszul-signed Lie bracket relative to a family of submodules `ℒ`. The family
need not be a direct-sum decomposition, and every axiom quantifies over elements of some
`ℒ p`. It is a graded Lie algebra in the usual sense when `ℒ` is an internal grading, that
is when `DirectSum.Decomposition ℒ` holds, and `2` and `3` are invertible in `R`; in
characteristics `2` and `3` the usual definition also requires even self-brackets and odd
triple self-brackets to vanish, which these axioms do not imply. -/
structure IsSignedGradedLieAlgebra (ℒ : ℤ → Submodule R L) (b : L →ₗ[R] L →ₗ[R] L) : Prop where
  /-- The bracket adds degrees. -/
  bracket_mem : ∀ {p q : ℤ} {x y : L}, x ∈ ℒ p → y ∈ ℒ q → b x y ∈ ℒ (p + q)
  /-- Koszul-signed antisymmetry. -/
  antisymm : ∀ {p q : ℤ} {x y : L}, x ∈ ℒ p → y ∈ ℒ q →
    b x y = -((p * q).negOnePow • b y x)
  /-- Bracketing with a homogeneous element is a signed derivation. -/
  jacobi : ∀ {p q : ℤ} {x y : L}, x ∈ ℒ p → y ∈ ℒ q → ∀ z : L,
    b x (b y z) = b (b x y) z + (p * q).negOnePow • b y (b x z)

namespace IsSignedGradedLieAlgebra

variable {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}

/-- The self-bracket of an even homogeneous element is its own negative. This is the
characteristic-free content of `bracket_self_eq_zero`. -/
theorem bracket_self_eq_neg (h : IsSignedGradedLieAlgebra ℒ b) {p : ℤ} {x : L}
    (hx : x ∈ ℒ p) (hp : Even p) : b x x = -b x x := by
  simpa only [Int.negOnePow_mul_self, Int.negOnePow_even p hp, one_smul] using h.antisymm hx hx

/-- The self-bracket of an even homogeneous element vanishes when `2` is invertible. -/
theorem bracket_self_eq_zero [Invertible (2 : R)] (h : IsSignedGradedLieAlgebra ℒ b)
    {p : ℤ} {x : L} (hx : x ∈ ℒ p) (hp : Even p) : b x x = 0 :=
  eq_zero_of_eq_neg_of_invertible_two (R := R) (h.bracket_self_eq_neg hx hp)

/-- Swapping the arguments of a homogeneous element and its self-bracket only changes the sign:
the Koszul sign of the degrees `p + p` and `p` is `+1`. -/
theorem bracket_bracket_self_eq_neg (h : IsSignedGradedLieAlgebra ℒ b) {p : ℤ} {x : L}
    (hx : x ∈ ℒ p) : b (b x x) x = -b x (b x x) := by
  have hsign : ((p + p) * p).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨p * p, by rw [add_mul]⟩
  simpa only [hsign, one_smul] using h.antisymm (h.bracket_mem hx hx) hx

/-- Bracketing an even homogeneous element against its own self-bracket vanishes, with no
hypothesis on the characteristic. -/
theorem bracket_self_bracket_self_eq_zero_of_even (h : IsSignedGradedLieAlgebra ℒ b)
    {p : ℤ} {x : L} (hx : x ∈ ℒ p) (hp : Even p) : b x (b x x) = 0 := by
  have hj := h.jacobi hx hx x
  rw [Int.negOnePow_mul_self, Int.negOnePow_even p hp, one_smul] at hj
  have hb : b (b x x) x = 0 := by
    have h' := hj.symm
    rwa [add_comm, add_eq_left] at h'
  have ha := h.bracket_bracket_self_eq_neg hx
  rw [hb] at ha
  exact neg_eq_zero.mp ha.symm

/-- Three times the triple self-bracket of a homogeneous element vanishes, with no hypothesis
on the characteristic. In even degrees the triple self-bracket itself already vanishes. -/
theorem three_nsmul_bracket_self_bracket_self_eq_zero (h : IsSignedGradedLieAlgebra ℒ b)
    {p : ℤ} {x : L} (hx : x ∈ ℒ p) : (3 : ℕ) • b x (b x x) = 0 := by
  rcases Int.even_or_odd p with hp | hp
  · rw [h.bracket_self_bracket_self_eq_zero_of_even hx hp, smul_zero]
  have hj := h.jacobi hx hx x
  rw [Int.negOnePow_mul_self, Int.negOnePow_odd p hp, Units.neg_smul, one_smul,
    h.bracket_bracket_self_eq_neg hx] at hj
  rw [three'_nsmul]
  calc
    _ = b x (b x x) - (-b x (b x x) + -b x (b x x)) := by abel
    _ = 0 := sub_eq_zero.mpr hj

/-- The triple self-bracket of a homogeneous element vanishes when `3` is invertible. In even
degrees this needs no hypothesis on the characteristic. -/
theorem bracket_self_bracket_self_eq_zero [Invertible (3 : R)]
    (h : IsSignedGradedLieAlgebra ℒ b) {p : ℤ} {x : L} (hx : x ∈ ℒ p) :
    b x (b x x) = 0 := by
  refine (isUnit_of_invertible (3 : R)).smul_eq_zero.mp ?_
  rw [ofNat_smul_eq_nsmul]
  exact h.three_nsmul_bracket_self_bracket_self_eq_zero hx

/-- The zero bracket satisfies the signed axioms for every family of pieces. -/
theorem zero (ℒ : ℤ → Submodule R L) : IsSignedGradedLieAlgebra ℒ 0 where
  bracket_mem _ _ := by simp
  antisymm _ _ := by simp
  jacobi _ _ _ := by simp

end IsSignedGradedLieAlgebra

/-- A Koszul-signed bracket together with a square-zero differential of homological degree
`-1` satisfying the signed Leibniz rule, relative to a family of submodules `ℒ`. As for
`IsSignedGradedLieAlgebra`, `ℒ` need not be a direct-sum decomposition and the fields
constrain only homogeneous elements; with `ℒ = ⊥` any bilinear `b` and any `d` with
`d ∘ d = 0` qualify. It is a differential graded Lie algebra in the usual sense when `ℒ` is
an internal grading, that is when `DirectSum.Decomposition ℒ` holds, and `2` and `3` are
invertible in `R`; in characteristics `2` and `3` the usual definition also requires even
self-brackets and odd triple self-brackets to vanish, which these axioms do not imply. -/
structure IsSignedDGLieAlgebra (ℒ : ℤ → Submodule R L)
    (b : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) : Prop extends IsSignedGradedLieAlgebra ℒ b where
  /-- The differential lowers degree by one. -/
  map_mem : ∀ {p : ℤ} {x : L}, x ∈ ℒ p → d x ∈ ℒ (p - 1)
  /-- The differential squares to zero. -/
  sq_zero (x : L) : d (d x) = 0
  /-- The differential is a signed derivation of the bracket. -/
  leibniz : ∀ {p : ℤ} {x : L}, x ∈ ℒ p → ∀ y : L,
    d (b x y) = b (d x) y + p.negOnePow • b x (d y)

namespace IsSignedDGLieAlgebra

variable {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L}

/-- A signed graded Lie algebra with zero differential is a DG Lie algebra. -/
theorem zero (h : IsSignedGradedLieAlgebra ℒ b) : IsSignedDGLieAlgebra ℒ b 0 where
  toIsSignedGradedLieAlgebra := h
  map_mem _ := by simp
  sq_zero _ := rfl
  leibniz _ _ := by simp

/-- The differential is a left derivation of the bracket against a cycle. The Leibniz axiom
constrains only homogeneous elements, so this needs an internal grading to decompose `x`. -/
theorem leibniz_of_map_eq_zero [DirectSum.Decomposition ℒ]
    (h : IsSignedDGLieAlgebra ℒ b d) {y : L} (hdy : d y = 0) (x : L) :
    d (b x y) = b (d x) y := by
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | homogeneous m => simpa [hdy] using h.leibniz m.property y
  | add u v hu hv => simp [hu, hv]

/-- The bracket of two cycles is a cycle. -/
theorem map_bracket_eq_zero_of_map_eq_zero [DirectSum.Decomposition ℒ]
    (h : IsSignedDGLieAlgebra ℒ b d) {x y : L} (hdx : d x = 0) (hdy : d y = 0) :
    d (b x y) = 0 := by
  rw [h.leibniz_of_map_eq_zero hdy x, hdx]
  simp

/-- Negating the differential preserves the homological DG Lie axioms. -/
theorem neg (h : IsSignedDGLieAlgebra ℒ b d) : IsSignedDGLieAlgebra ℒ b (-d) where
  toIsSignedGradedLieAlgebra := h.toIsSignedGradedLieAlgebra
  map_mem hx := (ℒ _).neg_mem (h.map_mem hx)
  sq_zero x := by simp [h.sq_zero]
  leibniz hx y := by simp [h.leibniz hx y, add_comm]

end IsSignedDGLieAlgebra

section Morphisms

variable {M N Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R Q]
  {ℒ : ℤ → Submodule R L} {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
  {𝒬 : ℤ → Submodule R Q}
  {bL : L →ₗ[R] L →ₗ[R] L} {bM : M →ₗ[R] M →ₗ[R] M} {bN : N →ₗ[R] N →ₗ[R] N}
  {bQ : Q →ₗ[R] Q →ₗ[R] Q}
  {dL : L →ₗ[R] L} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dQ : Q →ₗ[R] Q}

/-- A degree-zero bracket-preserving linear map commuting with the differentials. -/
structure SignedDGLieHom (hL : IsSignedDGLieAlgebra ℒ bL dL) (hM : IsSignedDGLieAlgebra ℳ bM dM)
    extends L →ₗ[R] M where
  /-- The map preserves every homogeneous piece. -/
  map_mem' : ∀ {p : ℤ} {x : L}, x ∈ ℒ p → toLinearMap x ∈ ℳ p
  /-- The map preserves the signed bracket. -/
  map_bracket' (x y : L) : toLinearMap (bL x y) = bM (toLinearMap x) (toLinearMap y)
  /-- The map commutes with the differentials. -/
  map_d' (x : L) : toLinearMap (dL x) = dM (toLinearMap x)

namespace SignedDGLieHom

variable {hL : IsSignedDGLieAlgebra ℒ bL dL} {hM : IsSignedDGLieAlgebra ℳ bM dM}
  {hN : IsSignedDGLieAlgebra 𝒩 bN dN}

/-- A DG Lie morphism is determined by its underlying linear map. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : SignedDGLieHom hL hM → L →ₗ[R] M) := by
  rintro ⟨f, hf, hb, hd⟩ ⟨g, hg, hbg, hdg⟩ h
  cases h
  rfl

instance : FunLike (SignedDGLieHom hL hM) L M where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective <| LinearMap.ext fun x => congrFun h x

instance : GradedFunLike (SignedDGLieHom hL hM) ℒ ℳ where
  map_mem f := f.map_mem'

instance : LinearMapClass (SignedDGLieHom hL hM) R L M where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

instance : CoeOut (SignedDGLieHom hL hM) (L →ₗ[R] M) := ⟨toLinearMap⟩

@[simp]
theorem coe_toLinearMap (f : SignedDGLieHom hL hM) : ⇑f.toLinearMap = f := rfl

@[simp]
theorem coe_mk (f : L →ₗ[R] M) (hmem) (hb) (hd) :
    ⇑(SignedDGLieHom.mk f hmem hb hd : SignedDGLieHom hL hM) = f := rfl

/-- Two DG Lie morphisms are equal when they agree on every element. -/
@[ext]
theorem ext {f g : SignedDGLieHom hL hM} (h : ∀ x, f x = g x) : f = g :=
  toLinearMap_injective <| LinearMap.ext h

/-- A DG Lie morphism preserves the signed bracket: `f (b x y) = b (f x) (f y)`. -/
@[simp]
theorem map_bracket (f : SignedDGLieHom hL hM) (x y : L) : f (bL x y) = bM (f x) (f y) :=
  f.map_bracket' x y

/-- A DG Lie morphism commutes with the differentials: `f (d x) = d (f x)`. -/
@[simp]
theorem map_d (f : SignedDGLieHom hL hM) (x : L) : f (dL x) = dM (f x) := f.map_d' x

/-- The identity DG Lie morphism. -/
protected def id (hL : IsSignedDGLieAlgebra ℒ bL dL) : SignedDGLieHom hL hL where
  toLinearMap := LinearMap.id
  map_mem' hx := hx
  map_bracket' _ _ := rfl
  map_d' _ := rfl

@[simp]
theorem id_toLinearMap (hL : IsSignedDGLieAlgebra ℒ bL dL) :
    (SignedDGLieHom.id hL).toLinearMap = LinearMap.id := (rfl)

@[simp]
theorem coe_id (hL : IsSignedDGLieAlgebra ℒ bL dL) : ⇑(SignedDGLieHom.id hL) = _root_.id := (rfl)

/-- The identity morphism evaluates to the identity. -/
@[simp]
theorem id_apply (hL : IsSignedDGLieAlgebra ℒ bL dL) (x : L) : SignedDGLieHom.id hL x = x :=
  congrFun (coe_id hL) x

/-- Composition of DG Lie morphisms. -/
def comp (g : SignedDGLieHom hM hN) (f : SignedDGLieHom hL hM) : SignedDGLieHom hL hN where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_mem' hx := Graded.map_mem g (Graded.map_mem f hx)
  map_bracket' x y := by
    simp only [LinearMap.comp_apply, f.map_bracket', g.map_bracket']
  map_d' x := by
    simp only [LinearMap.comp_apply, f.map_d', g.map_d']

@[simp]
theorem comp_toLinearMap (g : SignedDGLieHom hM hN) (f : SignedDGLieHom hL hM) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

@[simp]
theorem coe_comp (g : SignedDGLieHom hM hN) (f : SignedDGLieHom hL hM) :
    ⇑(g.comp f) = g ∘ f := (rfl)

/-- Composition evaluates as composition of functions. -/
@[simp]
theorem comp_apply (g : SignedDGLieHom hM hN) (f : SignedDGLieHom hL hM) (x : L) :
    g.comp f x = g (f x) :=
  congrFun (coe_comp g f) x

/-- The identity is a left identity for composition. -/
@[simp]
theorem id_comp (f : SignedDGLieHom hL hM) : (SignedDGLieHom.id hM).comp f = f := by
  ext x
  rw [comp_apply, id_apply]

/-- The identity is a right identity for composition. -/
@[simp]
theorem comp_id (f : SignedDGLieHom hL hM) : f.comp (SignedDGLieHom.id hL) = f := by
  ext x
  rw [comp_apply, id_apply]

/-- Composition of DG Lie morphisms is associative. -/
theorem comp_assoc {hQ : IsSignedDGLieAlgebra 𝒬 bQ dQ} (h : SignedDGLieHom hN hQ)
    (g : SignedDGLieHom hM hN) (f : SignedDGLieHom hL hM) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  simp

end SignedDGLieHom

end Morphisms

section Ordinary

variable {A : Type*} [LieRing A] [LieAlgebra R A]

/-- Mathlib's ordinary bracket is signed graded Lie for the grading concentrated in zero. -/
theorem isSignedGradedLieAlgebra_trivialGrading :
    IsSignedGradedLieAlgebra (trivialGrading R A) (LieAlgebra.ad R A) where
  bracket_mem hx hy := by
    rcases (mem_trivialGrading_iff R A).mp hx with rfl | rfl <;>
      rcases (mem_trivialGrading_iff R A).mp hy with rfl | rfl <;> simp
  antisymm hx hy := by
    rcases (mem_trivialGrading_iff R A).mp hx with rfl | rfl <;>
      rcases (mem_trivialGrading_iff R A).mp hy with rfl | rfl <;> simp
  jacobi hx hy z := by
    rcases (mem_trivialGrading_iff R A).mp hx with rfl | rfl <;>
      rcases (mem_trivialGrading_iff R A).mp hy with rfl | rfl <;> simp

/-- An ordinary Lie algebra, concentrated in degree zero with zero differential, is DG Lie. -/
theorem isSignedDGLieAlgebra_trivialGrading :
    IsSignedDGLieAlgebra (trivialGrading R A) (LieAlgebra.ad R A) 0 :=
  IsSignedDGLieAlgebra.zero isSignedGradedLieAlgebra_trivialGrading

end Ordinary

end TauCeti
