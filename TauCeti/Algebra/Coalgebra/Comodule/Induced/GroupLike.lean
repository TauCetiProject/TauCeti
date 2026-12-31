/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Inverse
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Induction of a character

Let `f : C →ₗc[R] D` be a morphism of coalgebras over a commutative ring `R`, with `C` flat, and
let `χ` be a group-like element of `D`. The base ring `R` is a right `D`-comodule through `χ`,
with coaction `r ↦ r ⊗ χ` (`TauCeti.Comodule.groupLike`). This file computes the comodule induced
from it (`TauCeti.Comodule.induced`): it is the subcomodule of the regular comodule `C`

```text
{c | ∑ f c₁ ⊗ c₂ = χ ⊗ c},
```

the `χ`-weight space of `C` for the left coaction of `D` through `f`, with `C` coacting by the
comultiplication.

For an affine monoid or group scheme `G = Spec C` and a closed submonoid `B = Spec D`, with `f` the
restriction of functions and `χ` a multiplicative function on `B` with `χ(1) = 1`, these are the
functions `F` on `G` with `F(b g) = χ(b) F(g)`, and `G` acts on them by right translation. When
`G` is an affine group scheme and `B` a closed subgroup scheme for which the quotient of `G` by
`B` exists and the quotient map is a `B`-torsor, `χ` is a character of `B` and these functions
are the global sections of the line bundle on the quotient attached to `χ`; for a Borel subgroup
of a reductive group they are the induced modules of highest weight theory. No such line bundle
is available for a general submonoid, where only the description by functions applies. The
identification with the induced comodule carries evaluation at the identity, the counit of
Frobenius reciprocity (`TauCeti.Comodule.inducedEval`), to the counit of `C`. For bialgebras the
weight spaces multiply: the product of functions of weights `χ` and `ψ` has weight `χ * ψ`.

No antipode is used, so the statements apply to bialgebras such as the coordinate ring of the
monoid of matrices. For Hopf algebras the antipode turns these functions into the functions with
`F(g b) = χ(b)⁻¹ F(g)` under left translation; see
`TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular`.

## Main declarations

* `LinearMap.leftSemiInvariants`: the elements `c` with `∑ f c₁ ⊗ c₂ = h ⊗ c`, for a linear
  map `f` and any `h`, as a subcomodule of the regular comodule.
* `GroupLike.leftWeightSubcomodule`: the functions with `F(b g) = χ(b) F(g)`, as a subcomodule of
  the regular comodule.
* `GroupLike.matrixCoefficient_mem_leftWeightSubcomodule`: the matrix coefficients of a linear
  functional that is semi-invariant of weight `χ` are functions with `F(b g) = χ(b) F(g)`.
* `GroupLike.apply_eq_counit_smul_of_mem_leftWeightSubcomodule`: such a function restricts along
  `f` to `F(1) χ`.
* `TauCeti.Comodule.mem_induced_groupLike_iff`: the cotensor equalizer for a module on which `D`
  coacts through `χ`.
* `TauCeti.Comodule.inducedGroupLikeHom` and `TauCeti.Comodule.inducedGroupLikeInv`: the mutually
  inverse comodule morphisms between the comodule induced from `χ` and
  `GroupLike.leftWeightSubcomodule`, given by `r ⊗ c ↦ r • c` and `c ↦ 1 ⊗ c`.
* `TauCeti.Comodule.inducedFunctorObjGroupLikeIso`: these morphisms as an isomorphism in the
  category of comodules.
* `TauCeti.Comodule.counit_inducedGroupLikeHom`: evaluation at the identity is the counit.
* `GroupLike.mul_mem_leftWeightSubcomodule` and `GroupLike.pow_mem_leftWeightSubcomodule`: weights
  add under multiplication of functions.
* `GroupLike.leftWeightSubcomodule_mul_ne_bot` and `GroupLike.leftWeightSubcomodule_pow_ne_bot`:
  products of characters with a nonzero weight space have a nonzero weight space when `C` has no
  zero divisors, and powers when `C` is reduced.
* `GroupLike.val_mem_leftWeightSubcomodule_mapGroupLike`: a character of `C`, as a function, has
  left weight its restriction along `f`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and II.2.1.
* J. S. Milne, *Algebraic Groups* (2017), Definition 22.21.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

universe u v w x

namespace TauCeti.Comodule

section SemiInvariants

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D]

/-- For a linear map `f : C → D` and an element `h` of `D`, the elements `c` of `C` with
`∑ f c₁ ⊗ c₂ = h ⊗ c` form a subcomodule of the regular comodule. For a function on a group this
says that the function is semi-invariant under the left translations by a subgroup, and the coaction
is the right translation. -/
noncomputable def _root_.LinearMap.leftSemiInvariants (f : C →ₗ[R] D) (h : D) : Subcomodule R C C :=
  Hom.ker (Hom.cofreeLift (C := C) f -
    Hom.cofreeLift (C := C) (LinearMap.toSpanSingleton R D h ∘ₗ Coalgebra.counit))

/-- An element `c` is left semi-invariant exactly when `∑ f c₁ ⊗ c₂ = h ⊗ c`. -/
@[simp]
theorem _root_.LinearMap.mem_leftSemiInvariants {f : C →ₗ[R] D} {h : D} {c : C} :
    c ∈ f.leftSemiInvariants h ↔ f.rTensor C (Coalgebra.comul c) = h ⊗ₜ[R] c := by
  -- `sub_eq_zero` needs a group; this is the instance `Hom.sub_apply` uses for the difference
  -- in `leftSemiInvariants`.
  let _ : AddCommGroup (D ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  rw [LinearMap.leftSemiInvariants, Hom.mem_ker, Hom.sub_apply, sub_eq_zero]
  simp [Hom.cofreeLift_apply, LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul]

/-- Left semi-invariance descends to a linear map with larger kernel: if
`(f ⊗ id) Δ(c) = f c₀ ⊗ c`, then `(g ⊗ id) Δ(c) = g c₀ ⊗ c`. -/
theorem _root_.LinearMap.leftSemiInvariants_le_of_ker_le
    {E : Type*} [AddCommMonoid E] [Module R E] (f : C →ₗ[R] D) (g : C →ₗ[R] E)
    (hfg : LinearMap.ker f ≤ LinearMap.ker g) {c₀ : C} :
    f.leftSemiInvariants (f c₀) ≤ g.leftSemiInvariants (g c₀) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup R
  intro c hc
  rw [LinearMap.mem_leftSemiInvariants] at hc ⊢
  have hex := Module.Flat.rTensor_exact C (LinearMap.exact_subtype_ker_map f)
  obtain ⟨y, hy⟩ := (hex (Coalgebra.comul c - c₀ ⊗ₜ[R] c)).mp (by
    rw [map_sub, hc, LinearMap.rTensor_tmul, sub_self])
  have h0 : g ∘ₗ (LinearMap.ker f).subtype = 0 :=
    LinearMap.ext fun x ↦ hfg x.property
  have := congrArg (g.rTensor C) hy
  rw [← LinearMap.rTensor_comp_apply, h0, map_sub, LinearMap.rTensor_zero,
    LinearMap.zero_apply, LinearMap.rTensor_tmul, eq_comm, sub_eq_zero] at this
  exact this

end SemiInvariants

end TauCeti.Comodule

namespace GroupLike

open TauCeti TauCeti.Comodule

section Coalgebra

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- The `χ`-weight space of a coalgebra `C` for the left coaction `c ↦ ∑ f c₁ ⊗ c₂` of `D`
through a coalgebra morphism `f : C →ₗc[R] D`, as a subcomodule of the regular comodule `C`. It
consists of the `c` with `∑ f c₁ ⊗ c₂ = χ ⊗ c` (`GroupLike.mem_leftWeightSubcomodule`): the
functions `F` with `F(b g) = χ(b) F(g)`, under right translation. -/
noncomputable def leftWeightSubcomodule (χ : GroupLike R D) (f : C →ₗc[R] D) :
    Subcomodule R C C :=
  (f : C →ₗ[R] D).leftSemiInvariants (χ : D)

/-- An element `c` has left weight `χ` exactly when `∑ f c₁ ⊗ c₂ = χ ⊗ c`. -/
@[simp]
theorem mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₗc[R] D} {c : C} :
    c ∈ χ.leftWeightSubcomodule f ↔
      (f : C →ₗ[R] D).rTensor C (Coalgebra.comul c) = (χ : D) ⊗ₜ[R] c :=
  LinearMap.mem_leftSemiInvariants

/-- **Matrix coefficients of a semi-invariant functional have its weight.** Let `φ` be a linear
functional on a `C`-comodule `M` which is semi-invariant of weight `χ` along `f`: the image under
`f` of the matrix coefficient `∑ φ(m₀) m₁` of every vector `m` is `φ(m) χ`. Then each of these
matrix coefficients has left weight `χ`. For a closed submonoid `B` of an affine monoid `G` this
reads: if `φ(b m) = χ(b) φ(m)` for `b` in `B`, then the function `g ↦ φ(g m)` satisfies
`F(b g) = χ(b) F(g)`. This is the morphism into the induced module that Frobenius reciprocity
attaches to `φ`. -/
theorem matrixCoefficient_mem_leftWeightSubcomodule {M : Type x} [AddCommMonoid M] [Module R M]
    [Comodule R C M] {χ : GroupLike R D} {f : C →ₗc[R] D} {φ : Module.Dual R M}
    (hφ : ∀ m, f (matrixCoefficient (C := C) φ m) = φ m • (χ : D)) (m : M) :
    matrixCoefficient (C := C) φ m ∈ χ.leftWeightSubcomodule f :=
  mem_leftWeightSubcomodule.mpr <|
    LinearMap.rTensor_comul_matrixCoefficient
      (LinearMap.mem_semiInvariantFunctionals.mpr fun v ↦ by simpa using hφ v) m

/-- **The restriction of a function of left weight `χ`.** A function `F` with
`F(b g) = χ(b) F(g)` restricts along `f` to `F(1) χ`: in terms of coalgebras, `f c = ε(c) • χ`. -/
theorem apply_eq_counit_smul_of_mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₗc[R] D}
    {c : C} (hc : c ∈ χ.leftWeightSubcomodule f) :
    f c = Coalgebra.counit (R := R) c • (χ : D) := by
  -- Apply `id ⊗ ε` to the weight equation `(f ⊗ id) (Δ c) = χ ⊗ c`.
  simpa using Coalgebra.apply_eq_counit_smul_of_rTensor_comul_eq_tmul
    (mem_leftWeightSubcomodule.mp hc)

end Coalgebra

section Bialgebra

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [Semiring D] [Bialgebra R D]

/-- The constant function `1` has trivial left weight. -/
theorem one_mem_leftWeightSubcomodule (f : C →ₐc[R] D) :
    (1 : C) ∈ (1 : GroupLike R D).leftWeightSubcomodule f.toCoalgHom := by
  rw [mem_leftWeightSubcomodule, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul]
  simp

/-- An element `c` has left weight `χ` exactly when `(f ⊗ id) (Δ c) = χ ⊗ c`, where `f ⊗ id` is
the tensor product of the algebra maps: this form is multiplicative in `c`. -/
theorem mem_leftWeightSubcomodule_iff_map_comul {χ : GroupLike R D} {f : C →ₐc[R] D} {c : C} :
    c ∈ χ.leftWeightSubcomodule f.toCoalgHom ↔
      Algebra.TensorProduct.map (f : C →ₐ[R] D) (AlgHom.id R C) (Coalgebra.comul c) =
        (χ : D) ⊗ₜ[R] c := by
  -- The coalgebra map and the algebra map of `f` have the same underlying linear map.
  rw [mem_leftWeightSubcomodule, BialgHom.toCoalgHom_toLinearMap,
    ← BialgHom.toAlgHom_toLinearMap, ← AlgHom.toLinearMap_eq_coe,
    AlgHom.rTensor_toLinearMap_apply]

/-- **Weights add under multiplication.** The product of functions of left weights `χ` and `ψ`
has left weight `χ * ψ`. -/
theorem mul_mem_leftWeightSubcomodule {χ ψ : GroupLike R D} {f : C →ₐc[R] D} {a b : C}
    (ha : a ∈ χ.leftWeightSubcomodule f.toCoalgHom)
    (hb : b ∈ ψ.leftWeightSubcomodule f.toCoalgHom) :
    a * b ∈ (χ * ψ).leftWeightSubcomodule f.toCoalgHom := by
  -- `f ⊗ id` is multiplicative, and so is the comultiplication.
  rw [mem_leftWeightSubcomodule_iff_map_comul] at ha hb ⊢
  rw [Bialgebra.comul_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, val_mul]

/-- The `n`th power of a function of left weight `χ` has left weight `χ ^ n`. -/
theorem pow_mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₐc[R] D} {a : C}
    (ha : a ∈ χ.leftWeightSubcomodule f.toCoalgHom) (n : ℕ) :
    a ^ n ∈ (χ ^ n).leftWeightSubcomodule f.toCoalgHom := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact one_mem_leftWeightSubcomodule f
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_leftWeightSubcomodule ih ha

/-- If there are nonzero functions of left weights `χ` and `ψ`, then there is one of left weight
`χ * ψ`, provided that `C` has no zero divisors. -/
theorem leftWeightSubcomodule_mul_ne_bot [NoZeroDivisors C] {χ ψ : GroupLike R D} {f : C →ₐc[R] D}
    (hχ : χ.leftWeightSubcomodule f.toCoalgHom ≠ ⊥)
    (hψ : ψ.leftWeightSubcomodule f.toCoalgHom ≠ ⊥) :
    (χ * ψ).leftWeightSubcomodule f.toCoalgHom ≠ ⊥ := by
  obtain ⟨a, ha, ha₀⟩ := Subcomodule.ne_bot_iff.mp hχ
  obtain ⟨b, hb, hb₀⟩ := Subcomodule.ne_bot_iff.mp hψ
  exact Subcomodule.ne_bot_iff.mpr
    ⟨a * b, mul_mem_leftWeightSubcomodule ha hb, mul_ne_zero ha₀ hb₀⟩

/-- If there is a nonzero function of left weight `χ`, then there is one of left weight `χ ^ n`,
provided that `C` is reduced. -/
theorem leftWeightSubcomodule_pow_ne_bot [IsReduced C] {χ : GroupLike R D} {f : C →ₐc[R] D}
    (hχ : χ.leftWeightSubcomodule f.toCoalgHom ≠ ⊥) (n : ℕ) :
    (χ ^ n).leftWeightSubcomodule f.toCoalgHom ≠ ⊥ := by
  obtain ⟨a, ha, ha₀⟩ := Subcomodule.ne_bot_iff.mp hχ
  exact Subcomodule.ne_bot_iff.mpr ⟨a ^ n, pow_mem_leftWeightSubcomodule ha n, pow_ne_zero n ha₀⟩

/-- **Characters are weight functions.** A character `g` of `C`, as a function, has left weight
its restriction `f g` along `f`: it satisfies `g(b x) = g(b) g(x)`. -/
theorem val_mem_leftWeightSubcomodule_mapGroupLike (g : GroupLike R C) (f : C →ₐc[R] D) :
    (g : C) ∈ (f.mapGroupLike g).leftWeightSubcomodule f.toCoalgHom := by
  rw [mem_leftWeightSubcomodule, g.isGroupLikeElem_val.comul_eq_tmul_self,
    LinearMap.rTensor_tmul, BialgHom.val_mapGroupLike, BialgHom.toCoalgHom_toLinearMap,
    LinearMap.coe_ofClass]

end Bialgebra

end GroupLike

namespace TauCeti.Comodule

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (f : C →ₗc[R] D) (χ : GroupLike R D)

/-- **The cotensor equalizer for a character.** Let `D` coact on a module `M` through a
group-like element `χ`. A tensor `t ∈ M ⊗[R] C` lies in the induced comodule exactly when
`(id ⊗ (f ⊗ id) ∘ Δ) t = (id ⊗ (χ ⊗ ·)) t` in `M ⊗[R] (D ⊗[R] C)`. -/
theorem mem_induced_groupLike_iff {M : Type x} [AddCommMonoid M] [Module R M] {t : M ⊗[R] C} :
    letI := groupLike (R := R) (C := D) (M := M) χ
    t ∈ induced f M ↔
      ((f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul).lTensor M t =
        (TensorProduct.mk R D C (χ : D)).lTensor M t := by
  let _ := groupLike (R := R) (C := D) (M := M) χ
  have h : (coact (R := R) (C := D) (M := M)).rTensor C t =
      (TensorProduct.assoc R M D C).symm ((TensorProduct.mk R D C (χ : D)).lTensor M t) := by
    induction t using TensorProduct.inductionOn with
    | tmul m c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_induced_iff, h, (TensorProduct.assoc R M D C).symm.injective.eq_iff, eq_comm]

/-- The tensor `1 ⊗ c` lies in the comodule induced from the character `χ` exactly when `c` has
left weight `χ`. -/
theorem one_tmul_mem_induced_groupLike_iff {c : C} :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (1 : R) ⊗ₜ[R] c ∈ induced f R ↔ c ∈ χ.leftWeightSubcomodule f := by
  rw [mem_induced_groupLike_iff, GroupLike.mem_leftWeightSubcomodule, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    ← TensorProduct.lid_symm_apply, ← TensorProduct.lid_symm_apply,
    (TensorProduct.lid R (D ⊗[R] C)).symm.injective.eq_iff]

/-- The comodule morphism `c ↦ 1 ⊗ c` from the functions of left weight `χ` to the comodule
induced from the character `χ`. -/
noncomputable def inducedGroupLikeInv :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Hom R C (χ.leftWeightSubcomodule f) (induced f R) :=
  letI := groupLike (R := R) (C := D) (M := R) χ
  ((Hom.cofreeLift (C := C) (Coalgebra.counit (R := R) (A := C))).comp
    (Subcomodule.subtype (χ.leftWeightSubcomodule f))).codRestrict (induced f R) fun c ↦ by
      rw [Hom.comp_apply, Subcomodule.subtype_apply, Hom.cofreeLift_apply, instSelf_coact,
        Coalgebra.rTensor_counit_comul]
      exact (one_tmul_mem_induced_groupLike_iff f χ).mpr c.property

/-- The comparison `inducedGroupLikeInv` sends `c` to `1 ⊗ c`. -/
@[simp]
theorem coe_inducedGroupLikeInv_apply (c : χ.leftWeightSubcomodule f) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (inducedGroupLikeInv f χ c : R ⊗[R] C) = (1 : R) ⊗ₜ[R] (c : C) := by
  rw [inducedGroupLikeInv, Hom.codRestrict_apply, Hom.comp_apply, Subcomodule.subtype_apply,
    Hom.cofreeLift_apply, instSelf_coact, Coalgebra.rTensor_counit_comul]

/-- The comparison `c ↦ 1 ⊗ c` is bijective. -/
theorem inducedGroupLikeInv_bijective :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Function.Bijective (inducedGroupLikeInv f χ) := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  refine ⟨fun c c' h ↦ Subtype.ext ?_, fun t ↦ ?_⟩
  · have h' := congrArg (fun s : induced f R ↦ TensorProduct.lid R C (s : R ⊗[R] C)) h
    simpa using h'
  · have ht : (1 : R) ⊗ₜ[R] TensorProduct.lid R C (t : R ⊗[R] C) = (t : R ⊗[R] C) := by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
    refine ⟨⟨TensorProduct.lid R C (t : R ⊗[R] C),
      (one_tmul_mem_induced_groupLike_iff f χ).mp (ht.symm ▸ t.property)⟩, Subtype.ext ?_⟩
    rw [coe_inducedGroupLikeInv_apply, ht]

/-- **Induction of a character.** The comodule induced from the base ring, on which `D` coacts
through the group-like element `χ`, is the comodule of functions of left weight `χ`: the
morphism `r ⊗ c ↦ r • c` is the inverse of `inducedGroupLikeInv`. -/
noncomputable def inducedGroupLikeHom :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Hom R C (induced f R) (χ.leftWeightSubcomodule f) :=
  letI := groupLike (R := R) (C := D) (M := R) χ
  Hom.inverse (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ)

/-- The comparison `inducedGroupLikeHom` is inverse to `inducedGroupLikeInv` on the induced
comodule. -/
@[simp]
theorem inducedGroupLikeInv_inducedGroupLikeHom
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    inducedGroupLikeInv f χ (inducedGroupLikeHom f χ t) = t := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  exact congrArg (fun k ↦ k t)
    (Hom.comp_inverse (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ))

/-- The comparison `inducedGroupLikeHom` is inverse to `inducedGroupLikeInv` on the functions of
left weight `χ`. -/
@[simp]
theorem inducedGroupLikeHom_inducedGroupLikeInv (c : χ.leftWeightSubcomodule f) :
    inducedGroupLikeHom f χ (inducedGroupLikeInv f χ c) = c := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  exact congrArg (fun k ↦ k c)
    (Hom.inverse_comp_self (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ))

/-- The comparison `inducedGroupLikeHom` sends `r ⊗ c` to `r • c`. -/
@[simp]
theorem coe_inducedGroupLikeHom_apply
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (inducedGroupLikeHom f χ t : C) = TensorProduct.lid R C (t : R ⊗[R] C) := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  have h := congrArg Subtype.val (inducedGroupLikeInv_inducedGroupLikeHom f χ t)
  rw [coe_inducedGroupLikeInv_apply] at h
  rw [← h, TensorProduct.lid_tmul, one_smul]

/-- **Evaluation at the identity is the counit.** Under the identification of the comodule
induced from `χ` with the functions of left weight `χ`, the counit of Frobenius reciprocity
`inducedEval` is the counit of `C`. -/
theorem counit_inducedGroupLikeHom
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    letI := Corestrict (M := induced f R) f
    Coalgebra.counit (R := R) (inducedGroupLikeHom f χ t : C) = inducedEval f t := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  rw [coe_inducedGroupLikeHom_apply, inducedEval_apply, cofreeCounit_def]
  generalize (t : R ⊗[R] C) = s
  induction s using TensorProduct.inductionOn with
  | tmul r c => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

section

variable {R : Type u} [CommRing R] {C : Type max u v} [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [Module.Flat R C] {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (f : C →ₗc[R] D) (χ : GroupLike R D)

/-- **Induction of a character, as an isomorphism of comodules.** The induction functor sends the
base ring, on which `D` coacts through the group-like element `χ`, to the comodule of functions of
left weight `χ`. -/
noncomputable def inducedFunctorObjGroupLikeIso :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (ComoduleCat.inducedFunctor f).obj (.of R D R) ≅ .of R C (χ.leftWeightSubcomodule f) :=
  letI := groupLike (R := R) (C := D) (M := R) χ
  { hom := inducedGroupLikeHom f χ
    inv := inducedGroupLikeInv f χ
    hom_inv_id := by
      apply ComoduleCat.hom_ext
      intro t
      rw [ComoduleCat.comp_apply, ComoduleCat.id_apply]
      exact inducedGroupLikeInv_inducedGroupLikeHom f χ t
    inv_hom_id := by
      apply ComoduleCat.hom_ext
      intro c
      rw [ComoduleCat.comp_apply, ComoduleCat.id_apply]
      exact inducedGroupLikeHom_inducedGroupLikeInv f χ c }

/-- The isomorphism `inducedFunctorObjGroupLikeIso` is the morphism `inducedGroupLikeHom`. -/
@[simp]
theorem inducedFunctorObjGroupLikeIso_hom :
    (inducedFunctorObjGroupLikeIso.{u, v, w} f χ).hom = inducedGroupLikeHom f χ := (rfl)

/-- The inverse of `inducedFunctorObjGroupLikeIso` is the morphism `inducedGroupLikeInv`. -/
@[simp]
theorem inducedFunctorObjGroupLikeIso_inv :
    (inducedFunctorObjGroupLikeIso.{u, v, w} f χ).inv = inducedGroupLikeInv f χ := (rfl)

end

end TauCeti.Comodule
