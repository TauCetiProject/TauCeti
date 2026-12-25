/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.CenterCoeff.Integrality
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FiniteIwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean.Straightening
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Fourier coefficients along the centre are governed by their unimodular coefficients

Let `E` be a CM field containing primitive fourth and seventh roots of unity, `D` a rational
isotropic splitting of a hermitian space `V` over its core `V₀` along `p`, and `f_{D,T}` the
Fourier coefficient of a function `f` on `G(s)` along the centre of the unipotent radical of `D`
at `T ∈ M_p(E)` with `det T ≠ 0` (`TauCeti.IsotropicSplitting.centerCoeff`). Let `S` be a set of
finite places stable under conjugation, and `A` a splitting with frame `ι u` and dual frame `ι v`
for columns `u`, `v` of `V₀`, which are then isotropic with `u* J₀ v = 1`. Let `f⁺` be the partial
mean along `u` of `f_{D,T}` and `φ⁺_g(a) = f⁺(n_v(a) g)` the shifted mean
(`TauCeti.IsotropicSplitting.shiftedMean`), and `f⁻`, `φ⁻` the same along `v`. Let `C` and `C'` be
splittings with frames `(ι u, k)` and `(ι v, k)` whose finite adelic frames are integral.

Throughout, `f` is continuous, left invariant under the rational points and right invariant under
the points of `K₀` supported on `S`, and the partial means `f⁺` and `f⁻` are shear invariant along
`ι u` and `ι v`, for a nonempty set `U` of finite places, at the points fixing the frame of `D` off
`S`.

A point `Y` is straight if it agrees on `S` with a point `Z` acting on the finite adelic frames
`k_A`, `l_A` and `k` by `α`, `α⁻*` and `γ ∈ GL_p(𝔸_f)`; the lattice of `γ` at `S` is then a
straight lattice of `f` at `T` when `φ⁺_Y ≠ 0` (`TauCeti.IsotropicSplitting.straightLattices`).
The straight lattices are integral for `T` (Siegel bracket `T[γ]` integral at `S`), so one of them
is maximal. At a maximal lattice the supports of `φ⁺_Y` and `φ⁻_Y` lie in the lattice of `γ`, so
`T[γ]` is unimodular at `S`. Hence if the coefficient `f_{D,T}` vanishes at the points agreeing on
`S` with a point acting on `k` by such a `γ`, then `f_{D,T} = 0` on the stabiliser of
`(1 - e_S) k`.

## Main results

* `TauCeti.IsotropicSplitting.exists_agreesOnCut_partialMean_ne_zero`: a point `X` agreeing on `S`
  with some `g`, with `f⁺(X) ≠ 0`, gives a straight point `Y` with `f⁺(Y) ≠ 0`.
* `TauCeti.IsotropicSplitting.inv_mul_smul_mem_sIntegralAdeles_of_shiftedMean_ne_zero`: at a
  maximal straight lattice `γ`, the support of `φ⁺_Y` lies in the lattice of `γ` up to `α`.
* `TauCeti.IsotropicSplitting.inv_siegelBracket_mem_matrix_sIntegralAdeles_of_maximal`: at a
  maximal straight lattice `γ`, `T[γ]⁻¹` is integral at `S`.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_zero_of_forall_unimodular`: if `f_{D,T}` vanishes at
  the points agreeing on `S` with a point acting on `k` by some `γ` with `T[γ]` unimodular at `S`,
  then `f_{D,T}` vanishes on the stabiliser of `(1 - e_S) k`.

## Attribution

Adapted from `New.Exchange.exists_mem_stdLevel_actsOnFrame_fromBlocks`,
`New.Exchange.exists_straightPoint`, `New.Exchange.StraightPoint.isIntMatrix_of_shiftedMean_ne_zero`
and `New.Exchange.centreCoeff_eq_zero_of_unimodular` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The argument is adapted from Freitag's theory
of singular forms [Freitag1991]; the theorem is not a statement taken from the book. In the formal
source a straight point is a structure with base-adapted splittings and points agreeing on
`S ∪ conj S`; here it is a point agreeing on the cut along a conjugation stable `S` with a point
acting on the finite adelic frames, the frames of `A` and `C` are hypotheses, and maximality among
straight lattices comes from `TauCeti.WeilData.exists_forall_inv_mul_mem_matrix_sIntegralAdeles` in
place of a minimal dual index (`New.Exchange.dualIndex`).

## References

* [Freitag1991] E. Freitag, *Singular Modular Forms and Theta Relations*, Lecture Notes in
  Mathematics 1487, Springer (1991).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

/-! ### Straight lattices -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ n₂ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}
  {D : IsotropicSplitting V.gram V₀.gram p} {j : Eˣ} {u v : Matrix n₀ Unit E}
  {A : IsotropicSplitting V.gram V₁.gram Unit}
  {C C' : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)}
  {f : adelicUnitaryGroup E s → ℂ} {T : Matrix p p E} {U : Set (HeightOneSpectrum (𝓞 E))}
  {S : Set (HeightOneSpectrum (𝓞 E))} {hS : conjPlace ⁻¹' S = S}

variable (D A hS) in
/-- The **straight lattices** of `f` at `T` along `u` and `v`: the matrices `γ ∈ GL_p(𝔸_f)` for
which some `Y` agrees on `S` with a point `Z` acting on the finite adelic frames `k_A`, `l_A` and
`k` by some `α`, `α⁻*` and `γ`, and the shifted mean `a ↦ φ⁺_Y(a) = f⁺(n_v(a) Y)` is not
identically zero. Here `f⁺` is the partial mean along `u` of the Fourier coefficient `f_{D,T}`. -/
def straightLattices (hj : star (j : E) = -j) (u v : Matrix n₀ Unit E) (T : Matrix p p E)
    (f : adelicUnitaryGroup E s → ℂ) : Set (GL p 𝔸ᶠ[E]) :=
  {γ | ∃ (Y Z : adelicUnitaryGroup E s) (α : Matrix Unit Unit 𝔸ᶠ[E]), AgreesOnCut D hS Y Z ∧
    ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.k = A.finiteSplitting.k * α ∧
    ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.l = A.finiteSplitting.l * α⁻¹ᴴ ∧
    ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]) ∧
    D.shiftedMean hj u v T f Y ≠ 0}

/-- Membership in the straight lattices, unfolded. -/
theorem mem_straightLattices_iff {hj : star (j : E) = -j} {γ : GL p 𝔸ᶠ[E]} :
    γ ∈ straightLattices D A hS hj u v T f ↔
      ∃ (Y Z : adelicUnitaryGroup E s) (α : Matrix Unit Unit 𝔸ᶠ[E]), AgreesOnCut D hS Y Z ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          A.finiteSplitting.k = A.finiteSplitting.k * α ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          A.finiteSplitting.l = A.finiteSplitting.l * α⁻¹ᴴ ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]) ∧
        D.shiftedMean hj u v T f Y ≠ 0 :=
  Iff.rfl

/-- **Straightening after the Iwasawa decomposition along the flag.** In the setting of
`exists_agreesOnCut_partialMean_ne_zero_of_mul_k`, let `E` contain primitive fourth and seventh
roots of unity, let `X` agree on `S` with `g`, and let `f⁺(X) ≠ 0`. Then there are `κ ∈ K₀` and a
block upper triangular `b ∈ GL(𝔸_f)`, with invertible lower diagonal block `γ`, by which `g_f κ`
acts on the finite adelic frame `(k_A, k)` of `C`, and a point `Y` with `f⁺(Y) ≠ 0` that agrees on
`S` with a point `Z` acting on the finite adelic frames `k_A`, `l_A` and `k` by `b₁₁`, `b₁₁⁻*` and
`γ`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_and_partialMean_ne_zero
    {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j)
    (hA : A.k = D.ι * u) (hC : C.k = fromCols (D.ι * u) D.k)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hAD : A.kCoord * D.k = 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    (h_ne : D.partialMean hj u T f X ≠ 0) :
    ∃ κ ∈ integralAdelicUnitaryGroup E n, ∃ (b : GL (Unit ⊕ p) 𝔸ᶠ[E]) (γ : GL p 𝔸ᶠ[E]),
      (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₂₁ = 0 ∧
      (γ : Matrix p p 𝔸ᶠ[E]) = (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₂₂ ∧
      (((adelicUnitaryGroup.finitePart E s g * κ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]) * C.finiteSplitting.k =
          C.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]) ∧
      ∃ Y Z : adelicUnitaryGroup E s, AgreesOnCut D hS Y Z ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          A.finiteSplitting.k =
            A.finiteSplitting.k * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₁₁ ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          A.finiteSplitting.l =
            A.finiteSplitting.l * (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]).toBlocks₁₁⁻¹ᴴ ∧
        ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]) ∧
        D.partialMean hj u T f Y ≠ 0 := by
  obtain ⟨κ, hκ, b, hB₂₁, hdet, hbk, hbkA, hbkD⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_toBlocks h₄ h₇ (by rw [hC, hA])
      (adelicUnitaryGroup.finitePart E s g)
  -- the finite part of `g κ` is `g_f κ`
  have hW : ((adelicUnitaryGroup.finitePart E s (g * adelicUnitaryGroup.ofFinite E s κ) :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) =
        (((adelicUnitaryGroup.finitePart E s g * κ : finiteAdelicUnitaryGroup E n) :
          GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
    rw [map_mul, adelicUnitaryGroup.finitePart_ofFinite]
  obtain ⟨Y, Z, hYZ, h₁, h₂, h₃, hY⟩ :=
    exists_agreesOnCut_partialMean_ne_zero_of_mul_k hj hA hC hΓ hf hU hK hAD h_shear hX hκ
      (by rw [hW]; exact hbkA) (by rw [hW]; exact hbkD) h_ne
  obtain ⟨γ, hγ⟩ := (isUnit_iff_isUnit_det _).2 hdet
  exact ⟨κ, hκ, b, γ, hB₂₁, hγ, hbk, Y, Z, hYZ, h₁, h₂, by rw [hγ]; exact h₃, hY⟩

/-- **Straight points.** In the setting of `exists_agreesOnCut_partialMean_ne_zero_of_mul_k`, let
`E` contain primitive fourth and seventh roots of unity. If `X` agrees on `S` with `g` and
`f⁺(X) ≠ 0`, then `f⁺(Y) ≠ 0` for a point `Y` that agrees on `S` with a point `Z` acting on the
finite adelic frames `k_A`, `l_A` and `k` by some `α`, `α⁻*` and `γ ∈ GL_p(𝔸_f)`. -/
theorem exists_agreesOnCut_partialMean_ne_zero {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j) (hA : A.k = D.ι * u)
    (hC : C.k = fromCols (D.ι * u) D.k) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hAD : A.kCoord * D.k = 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {X g : adelicUnitaryGroup E s} (hX : AgreesOnCut D hS X g)
    (h_ne : D.partialMean hj u T f X ≠ 0) :
    ∃ (Y Z : adelicUnitaryGroup E s) (α : Matrix Unit Unit 𝔸ᶠ[E]) (γ : GL p 𝔸ᶠ[E]),
      AgreesOnCut D hS Y Z ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        A.finiteSplitting.k = A.finiteSplitting.k * α ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        A.finiteSplitting.l = A.finiteSplitting.l * α⁻¹ᴴ ∧
      ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]) ∧
      D.partialMean hj u T f Y ≠ 0 := by
  obtain ⟨-, -, _, γ, -, -, -, Y, Z, hYZ, h₁, h₂, h₃, hY⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_and_partialMean_ne_zero (C := C)
      h₄ h₇ hj hA hC hΓ hf hU hK hAD h_shear hX h_ne
  exact ⟨Y, Z, _, γ, hYZ, h₁, h₂, h₃, hY⟩

/-- **Rows at a maximal lattice.** Let `E` contain primitive fourth and seventh roots of unity, let
`ι u` and `(ι u, k)` be the frames of `A` and `C`, with `k` in the core of `A` and the finite adelic
frames of `C` integral, and let `v* J₀ u = 1`. Let `f` be continuous, left invariant under the
rational points and right invariant under the points of `K₀` supported on `S`, and let the partial
mean `f⁺` along `u` be shear invariant along `ι u` at the points fixing the frame of `D` off `S`.
Let `Y` agree on `S` with a point `Z` acting on the finite adelic frames `k_A` and `k` by `α` and
`γ`, where `γ` is maximal among the straight lattices: every straight lattice `γ'` whose lattice
contains that of `γ` at `S` has the same lattice at `S`. If `φ⁺_Y(a) ≠ 0`, then `γ⁻¹ α a_f*` is
integral at `S`. -/
theorem inv_mul_smul_mem_sIntegralAdeles_of_shiftedMean_ne_zero {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j)
    (hA : A.k = D.ι * u) (hC : C.k = fromCols (D.ι * u) D.k)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hAD : A.kCoord * D.k = 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    (hvu : vᴴ * V₀.gram * u = 1)
    (hCk : ∀ i j, C.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E)
    (hCl : ∀ i j, C.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E)
    {Y Z : adelicUnitaryGroup E s} (hYZ : AgreesOnCut D hS Y Z) {α : Matrix Unit Unit 𝔸ᶠ[E]}
    {γ : GL p 𝔸ᶠ[E]}
    (hα : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.k = A.finiteSplitting.k * α)
    (hγ : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]))
    (h_max : ∀ γ' ∈ straightLattices D A hS hj u v T f,
      ((γ'⁻¹ * γ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix →
      ((γ⁻¹ * γ' : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix)
    {a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]}
    (ha : D.shiftedMean hj u v T f Y a ≠ 0) (i : p) :
    (((γ⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) * (α () () • a.2ᴴ)) i () ∈
      sIntegralAdeles (𝓞 E) E Sᶜ := by
  have hα' : α () () • a.2ᴴ = a.2ᴴ * α := by
    ext i j
    simp [Matrix.mul_apply, mul_comm, Unique.eq_default j]
  rw [hα']
  -- `n_v(a) Z` acts on the finite adelic frame `(k_A, k)` of `C` by `M`; its Iwasawa decomposition
  -- along the flag `k_A ⊂ (k_A, k)` is `n_v(a) Z κ`, acting by `B`, and straightening `n_v(a) Y`
  -- gives a point acting on `k` by `γ' = B₂₂`
  set M : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E] := fromBlocks α 0 (a.2ᴴ * α) γ
  have hGM := D.finitePart_adelicLineShift_mul_mul_k_eq_k_mul_fromBlocks hj hA (by rw [hC, hA]) hvu
    hα hγ a
  obtain ⟨κ, hκ, b, γ', hB₂₁, hγ', hbk, Y', Z', hYZ', hZ'k, hZ'l, hZ', hY'⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul_and_partialMean_ne_zero h₄ h₇ hj hA
      hC hΓ hf hU hK hAD h_shear (hYZ.adelicLineShift_mul hj v a) (by rwa [shiftedMean_def] at ha)
  set B := (b : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E])
  -- `R = B⁻¹ M` is the action of `κ⁻¹ ∈ K₀`, so it is integral, and `M = B R`
  set R := ((b⁻¹ : GL (Unit ⊕ p) 𝔸ᶠ[E]) : Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]) * M
  have hR : ∀ i j, R i j ∈ sIntegralAdeles (𝓞 E) E Sᶜ := fun i j ↦
    sIntegralAdeles_mono _ _ (Set.empty_subset _) (by
      rw [sIntegralAdeles_empty]
      exact C.finiteSplitting.inv_mul_mem_integralAdeles_of_mul_k hCk hCl hκ hGM hbk i j)
  have hMR : M = B * R := (b.mul_inv_cancel_left M).symm
  rw [← fromBlocks_toBlocks B, hB₂₁, ← fromBlocks_toBlocks R, fromBlocks_multiply,
    fromBlocks_inj] at hMR
  simp only [Matrix.zero_mul, zero_add] at hMR
  obtain ⟨-, -, h₂₁, h₂₂⟩ := hMR
  -- maximality: the lattice of `γ'` contains that of `γ`, so they agree
  have hγγ' : ((γ'⁻¹ * γ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) = R.toBlocks₂₂ := by
    rw [Units.val_mul, h₂₂, ← hγ']
    exact γ'.inv_mul_cancel_left _
  have hmax := h_max γ' (mem_straightLattices_iff.2 ⟨Y', Z', _, hYZ', hZ'k, hZ'l, hZ',
    fun h ↦ hY' (by rw [← D.shiftedMean_zero hj u v T f Y', h, Pi.zero_apply])⟩)
    (Subalgebra.mem_matrix.2 fun i j ↦ hγγ' ▸ hR (.inr i) (.inr j))
  have h : ((γ⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) * (a.2ᴴ * α) =
      ((γ⁻¹ * γ' : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) * R.toBlocks₂₁ := by
    rw [h₂₁, ← hγ', Units.val_mul, Matrix.mul_assoc]
  rw [h]
  exact mul_apply_mem (Subalgebra.mem_matrix.1 hmax) (fun i j ↦ hR (.inr i) (.inl j)) i ()

/-- **Straight lattices are integral for `T`.** If the finite adelic frame `k` of `D` is integral,
`f` is left invariant under the rational points and right invariant under the points of `K₀`
supported on `S`, then `T[γ]` is integral at `S` for every straight lattice `γ`. -/
theorem siegelBracket_mem_matrix_sIntegralAdeles_of_mem_straightLattices {Φ : CMType E}
    (W : WeilData Φ) (hj : star (j : E) = -j) (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hDk : ∀ i j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E) :
    ∀ γ ∈ straightLattices D A hS hj u v T f,
      W.siegelBracket T (γ : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  intro γ hγP
  obtain ⟨Y, Z, α, hYZ, -, -, hγ, hY⟩ := mem_straightLattices_iff.1 hγP
  exact D.siegelBracket_mem_matrix_sIntegralAdeles_of_shiftedMean_ne_zero hS W hΓ hK hDk hj u v
    hYZ.cut_eq hγ hY

/-- **Straight lattices exist.** In the setting of `exists_agreesOnCut_partialMean_ne_zero`, let
the frame and the dual frame of `A` be `ι u` and `ι v`, and let `det T ≠ 0`. If `f_{D,T}(g) ≠ 0`
at a point `g` fixing the frame of `D` off `S`, then there is a straight lattice. -/
theorem straightLattices_nonempty {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j) (hA : A.k = D.ι * u)
    (hAl : A.l = D.ι * v) (hC : C.k = fromCols (D.ι * u) D.k)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hT : T.det ≠ 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    {g : adelicUnitaryGroup E s}
    (hg : g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S))
    (hg_ne : D.centerCoeff T f g ≠ 0) :
    (straightLattices D A hS hj u v T f).Nonempty := by
  -- `u` and `v` are isotropic with `u* J₀ v = 1`, as the frames of `A` are dual
  have hu := D.conjTranspose_mul_core_mul_eq_zero_of_k_eq hA
  have hv := D.conjTranspose_mul_core_mul_eq_zero_of_k_eq (D₁ := A.swap) (by rw [swap_k, hAl])
  have huv := D.conjTranspose_mul_core_mul_eq_one_of_k_eq_of_l_eq hA hAl
  -- `f_{D,T}(g) ≠ 0` gives `φ⁺_g ≠ 0`, and straightening a shift of `g` gives a straight lattice
  obtain ⟨a, ha⟩ := Function.ne_iff.1
    (mt (D.centerCoeff_eq_zero_of_shiftedMean_eq_zero hj hΓ hf hu hv huv hT) hg_ne)
  obtain ⟨Y, Z, α, γ, hYZ, h₁, h₂, h₃, hY⟩ := exists_agreesOnCut_partialMean_ne_zero h₄ h₇ hj
    hA hC hΓ hf hU hK (D.kCoord_mul_k_of_l_eq hAl) h_shear
    ((⟨rfl, hg⟩ : AgreesOnCut D hS g g).adelicLineShift_mul hj v a)
    (by rwa [shiftedMean_def] at ha)
  exact ⟨γ, mem_straightLattices_iff.2 ⟨Y, Z, α, hYZ, h₁, h₂, h₃,
    fun h ↦ hY (by rw [← D.shiftedMean_zero hj u v T f Y, h, Pi.zero_apply])⟩⟩

/-- **`T[γ]` is unimodular at a maximal straight lattice.** In the setting of
`centerCoeff_eq_zero_of_forall_unimodular`, let `Y` agree on `S` with a point `Z` acting on the
finite adelic frames `k_A`, `l_A` and `k` by `α`, `α⁻*` and `γ`, with `φ⁺_Y ≠ 0`, where `γ` is
maximal among the straight lattices. Then `T[γ]⁻¹` is integral at `S`. -/
theorem inv_siegelBracket_mem_matrix_sIntegralAdeles_of_maximal {Φ : CMType E} (W : WeilData Φ)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j)
    (hA : A.k = D.ι * u) (hAl : A.l = D.ι * v)
    (hC : C.k = fromCols (D.ι * u) D.k) (hC' : C'.k = fromCols (D.ι * v) D.k)
    (hCk : ∀ i j, C.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E)
    (hCl : ∀ i j, C.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E)
    (hC'k : ∀ i j, C'.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E)
    (hC'l : ∀ i j, C'.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hT : T.det ≠ 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    (h_shear' : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * v) U (D.partialMean hj v T f) g)
    {Y Z : adelicUnitaryGroup E s} (hYZ : AgreesOnCut D hS Y Z) {α : Matrix Unit Unit 𝔸ᶠ[E]}
    {γ : GL p 𝔸ᶠ[E]}
    (hα : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.k = A.finiteSplitting.k * α)
    (hl : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.l = A.finiteSplitting.l * α⁻¹ᴴ)
    (hγ : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * (γ : Matrix p p 𝔸ᶠ[E]))
    (hY : D.shiftedMean hj u v T f Y ≠ 0)
    (h_max : ∀ γ' ∈ straightLattices D A hS hj u v T f,
      ((γ'⁻¹ * γ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix →
      ((γ⁻¹ * γ' : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix) :
    (W.siegelBracket T (γ : Matrix p p 𝔸ᶠ[E]))⁻¹ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  -- the swapped splitting `A.swap` has frame `ι v` and dual frame `ι u`, so `u` and `v` are
  -- isotropic with `u* J₀ v = v* J₀ u = 1`
  have hA' : A.swap.k = D.ι * v := by rw [swap_k, hAl]
  have hA'l : A.swap.l = D.ι * u := by rw [swap_l, hA]
  have hu := D.conjTranspose_mul_core_mul_eq_zero_of_k_eq hA
  have hv := D.conjTranspose_mul_core_mul_eq_zero_of_k_eq hA'
  have huv := D.conjTranspose_mul_core_mul_eq_one_of_k_eq_of_l_eq hA hAl
  have hvu := D.conjTranspose_mul_core_mul_eq_one_of_k_eq_of_l_eq hA' hA'l
  -- the finite frames of `A.swap` are those of `A`, exchanged
  have hA'k : A.swap.finiteSplitting.k = A.finiteSplitting.l := by
    rw [finiteSplitting_k, finiteSplitting_l, swap_k]
  have hA'l' : A.swap.finiteSplitting.l = A.finiteSplitting.k := by
    rw [finiteSplitting_k, finiteSplitting_l, swap_l]
  -- the supports of `φ⁺` and `φ⁻` lie in the lattice of `γ`
  have h_plus (a) (ha : D.shiftedMean hj u v T f Y a ≠ 0) (i : p) :
      ((γ : Matrix p p 𝔸ᶠ[E])⁻¹ * (α () () • a.2ᴴ)) i () ∈ sIntegralAdeles (𝓞 E) E Sᶜ := by
    rw [← coe_units_inv]
    exact inv_mul_smul_mem_sIntegralAdeles_of_shiftedMean_ne_zero h₄ h₇ hj hA hC hΓ hf hU hK
      (D.kCoord_mul_k_of_l_eq hAl) h_shear hvu hCk hCl hYZ hα hγ h_max ha i
  have h_minus (b) (hb : D.shiftedMean hj v u T f Y b ≠ 0) (i : p) :
      ((γ : Matrix p p 𝔸ᶠ[E])⁻¹ * ((α⁻¹ᴴ : Matrix Unit Unit 𝔸ᶠ[E]) () () • b.2ᴴ)) i () ∈
        sIntegralAdeles (𝓞 E) E Sᶜ := by
    rw [← coe_units_inv]
    refine inv_mul_smul_mem_sIntegralAdeles_of_shiftedMean_ne_zero h₄ h₇ hj hA' hC' hΓ hf hU hK
      (D.kCoord_mul_k_of_l_eq hA'l) h_shear' huv hC'k hC'l hYZ (by rw [hA'k]; exact hl) hγ
      ?_ hb i
    intro γ' hγ'
    obtain ⟨Y', Z', α', hYZ', h₁, h₂, h₃, h₄⟩ := mem_straightLattices_iff.1 hγ'
    have hα' : IsUnit α'.det := (isUnit_iff_isUnit_det _).1
      (A.swap.finiteSplitting.isUnit_of_mul_k h₁)
    refine h_max γ' (mem_straightLattices_iff.2
      ⟨Y', Z', α'⁻¹ᴴ, hYZ', by rw [← hA'l']; exact h₂, ?_, h₃, ?_⟩)
    · rw [← hA'k, conjTranspose_nonsing_inv, conjTranspose_conjTranspose,
        nonsing_inv_nonsing_inv _ hα']
      exact h₁
    · exact mt (D.shiftedMean_symm_eq_zero hj hΓ hf hu hv huv hT) h₄
  -- so `T[γ]⁻¹` is integral at `S`
  have hαu : IsUnit α.det :=
    (isUnit_iff_isUnit_det _).1 (A.finiteSplitting.isUnit_of_mul_k hα)
  have htt' : star ((α⁻¹ᴴ : Matrix Unit Unit 𝔸ᶠ[E]) () ()) * α () () = 1 := by
    have h := congrFun (congrFun (nonsing_inv_mul α hαu) ()) ()
    simpa [Matrix.mul_apply] using h
  exact D.inv_siegelBracket_mem_matrix_sIntegralAdeles hS hj hΓ hf hu hv huv W hT
    ((isUnit_iff_isUnit_det _).1 γ.isUnit) htt' hY h_plus h_minus

/-- **Fourier coefficients along the centre are governed by their unimodular coefficients**,
adapted from Freitag's theory of singular forms [Freitag1991]. Let `E` contain primitive fourth
and seventh roots of unity, `W` Weil data, `A` a splitting with frame `ι u` and dual frame `ι v`,
and `C`, `C'` splittings with frames `(ι u, k)` and `(ι v, k)` whose finite adelic frames are
integral. Let `f` be continuous, left invariant under the rational points and right invariant under
the points of `K₀` supported on `S`, let `det T ≠ 0`, and suppose that the partial means along `u`
and `v` are shear invariant along `ι u` and `ι v` at the points of the stabiliser of
`(1 - e_S) k`, for a nonempty set `U` of finite places. Suppose that `f_{D,T}` vanishes at every
point that agrees on `S` with a point acting on the finite adelic frame `k` by some `γ` with `T[γ]`
unimodular at `S`. Then `f_{D,T}` vanishes on the stabiliser of `(1 - e_S) k`. -/
theorem centerCoeff_eq_zero_of_forall_unimodular {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hj : star (j : E) = -j)
    (hA : A.k = D.ι * u) (hAl : A.l = D.ι * v)
    (hC : C.k = fromCols (D.ι * u) D.k) (hC' : C'.k = fromCols (D.ι * v) D.k)
    (hCk : ∀ i j, C.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E)
    (hCl : ∀ i j, C.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E)
    (hC'k : ∀ i j, C'.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E)
    (hC'l : ∀ i j, C'.finiteSplitting.l i j ∈ integralAdeles (𝓞 E) E)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f) (hU : U.Nonempty)
    (hK : ∀ h ∈ integralAdelicUnitaryGroup E n ⊓ finiteAdelicUnitaryGroup.supportedOn E n S,
      ∀ x, f (x * adelicUnitaryGroup.ofFinite E s h) = f x)
    (hT : T.det ≠ 0)
    (h_shear : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * u) U (D.partialMean hj u T f) g)
    (h_shear' : ∀ g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S),
      V.ShearInvariant (D.ι * v) U (D.partialMean hj v T f) g)
    (h_unimodular : ∀ (X g : adelicUnitaryGroup E s) (γ : Matrix p p 𝔸ᶠ[E]),
      AgreesOnCut D hS X g →
      ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        D.finiteSplitting.k = D.finiteSplitting.k * γ →
      W.siegelBracket T γ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix →
      (W.siegelBracket T γ)⁻¹ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix →
      D.centerCoeff T f X = 0)
    {g : adelicUnitaryGroup E s}
    (hg : g ∈ D.frameStabilizer (1, 1 - FiniteAdeleRing.indicatorOne (K := E) S)) :
    D.centerCoeff T f g = 0 := by
  by_contra hg_ne
  have hDk (i j) : D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E := by
    have h := hCk i (.inr j)
    rwa [D.finiteSplitting_k_eq_fromCols (by rw [hC, hA]), fromCols_apply_inr] at h
  have h_int := siegelBracket_mem_matrix_sIntegralAdeles_of_mem_straightLattices (A := A) (u := u)
    (v := v) (T := T) (hS := hS) W hj hΓ hK hDk
  -- a straight lattice which is maximal at `S`
  obtain ⟨γ, hγP, hmax⟩ := W.exists_forall_inv_mul_mem_matrix_sIntegralAdeles hS hT
    (straightLattices_nonempty h₄ h₇ hj hA hAl hC hΓ hf hU hK hT h_shear hg hg_ne) h_int
  obtain ⟨Y, Z, α, hYZ, hα, hl, hγ, hY⟩ := mem_straightLattices_iff.1 hγP
  have hinv := inv_siegelBracket_mem_matrix_sIntegralAdeles_of_maximal W h₄ h₇ hj hA hAl hC hC'
    hCk hCl hC'k hC'l hΓ hf hU hK hT h_shear h_shear' hYZ hα hl hγ hY hmax
  -- a nonzero term of `φ⁺_Y` contradicts the hypothesis
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hY
  obtain ⟨b, hb⟩ := D.exists_centerCoeff_ne_zero_of_shiftedMean_ne_zero hj u v T f Y ha
  exact hb (h_unimodular _ _ γ ((hYZ.adelicLineShift_mul hj v a).adelicLineShift_mul hj u b)
    (D.finitePart_adelicLineShift_mul_mul_k hj u b (D.finitePart_adelicLineShift_mul_mul_k hj v a
      hγ)) (h_int γ hγP) hinv)

end TauCeti.IsotropicSplitting
