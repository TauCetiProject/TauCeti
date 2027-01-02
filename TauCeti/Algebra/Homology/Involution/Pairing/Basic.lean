/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import TauCeti.Algebra.Homology.Involution.DualComplex
public import TauCeti.Algebra.Homology.Involution.HomotopyFixedPoints
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The complex of pairings and its transposition

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module (`TauCeti.ModuleWithInvolution.FormDual`). For chain complexes
`K` and `L` of left `R`-modules indexed by `ℤ`, a **pairing of degree `n`** of `K` with `L` is a
family of `R`-linear maps `K_p → D(L_q)`, one for every pair of degrees with `p + q + n = 0`; that
is, a family of `M`-valued pairings `K_p × L_q → M`, linear in the first variable through the second
action on `M` (`TauCeti.ModuleWithInvolution.secondAction`) and in the second variable through the
given action. They form the chain complex of abelian groups `Hom_R(K, DL)`
(`TauCeti.ModuleWithInvolution.pairingComplex`), whose differential is

`(d f)(x, y) = (-1)^q f (x, d y) + (-1)^(p + q) f (d x, y)`

for `x` of degree `p` and `y` of degree `q`. This is the differential `d ∘ f - (-1)ⁿ f ∘ d` of the
Hom complex, for the dual complex `DL` of `TauCeti.ModuleWithInvolution.formDualComplex`.

**Transposition.** Exchanging the variables of a pairing and applying the involution gives the
chain map `Hom_R(K, DL) ⟶ Hom_R(L, DK)` (`TauCeti.ModuleWithInvolution.pairingTranspose`),

`(T f)(y, x) = (-1)^(p q) J (f (x, y))`

for `x` of degree `p` and `y` of degree `q`. It needs no hypothesis on `J`, and transposing twice
is the identity. For `L = K` it is an involution of `Hom_R(K, DK)`, whose homotopy fixed points
(`TauCeti.ModuleWithInvolution.symmetricPairingComplex`) are formed with the standard resolution
of `ℤ` over `ℤ[C₂]` (`ChainComplex.homotopyFixedPoints`).

**Ranicki's symmetric structures.** For a complex `C` of finitely generated projective modules,
Ranicki's `n`-dimensional symmetric structures on `C` are the `n`-cycles of the homotopy fixed
points of `Hom_R(DC, C)`, for the involution transposing a map. Postcomposition with the bidual
map `C ⟶ DDC` (`TauCeti.ModuleWithInvolution.formDualComplexEval`) turns a map `DC → C` into a
pairing of `DC` with itself. This file works with the complex `Hom_R(DC, DDC)` of such pairings, on
which transposition is defined for every coefficient. It models Ranicki's complex `Hom_R(DC, C)`
only when the bidual map is an isomorphism, for instance when the terms of `C` are finitely
generated projective and the second action of `J` identifies `R` with `End_R(M)`. In the language
of Poincaré categories, `Hom_R(X, DX)` is a chain-level model of the bilinear part `map(X ⊗ X, M)`
of the symmetric structure, here at `X = DC`.

**Homotopy invariance.** Pulling back pairings along chain maps
(`TauCeti.ModuleWithInvolution.pairingComplexMap`) commutes with transposition, and takes
homotopic maps to homotopic maps (`Homotopy.pairingComplexMap`); so homotopy equivalences induce
homotopy equivalences of complexes of pairings (`HomotopyEquiv.pairingComplex`). The homotopy
induced by a homotopy `h` does not commute with transposition, but its failure to do so is the
boundary of the anti-invariant family `f ↦ ((x, y) ↦ (-1)^(p + 1) f (h x, h y))`. Hence `h` induces
a homotopy between the maps of homotopy fixed points as well
(`Homotopy.symmetricPairingComplexMap`), whose coefficients involve both `φ_{s + 1}` and the
transpose of `φ_s`. In particular a homotopy equivalence `K' ≃ K` induces a homotopy equivalence
between the homotopy fixed points (`HomotopyEquiv.symmetricPairingComplex`). Applied to the dual
`DC ≃ DC'` of a homotopy equivalence `C' ≃ C` (`HomotopyEquiv.formDualComplex`), this says that
the homology of `Hom_R(DC, DDC)^{hC₂}` depends only on the homotopy type of `C`
(`TauCeti.ModuleWithInvolution.quasiIso_symmetricPairingComplexMap_formDualComplexMap`).

## Main definitions

* `TauCeti.ModuleWithInvolution.pairingComplex`: the complex `Hom_R(K, DL)` of pairings.
* `TauCeti.ModuleWithInvolution.pairingComplexMap`: the pullback of pairings along chain maps.
* `TauCeti.ModuleWithInvolution.pairingTranspose`: the transposition `Hom_R(K, DL) ⟶ Hom_R(L, DK)`.
* `TauCeti.ModuleWithInvolution.symmetricPairingComplex`: the homotopy fixed points of the
  transposition on `Hom_R(K, DK)`.
* `TauCeti.ModuleWithInvolution.symmetricPairingHomologyForget`: the class of pairings underlying a
  symmetric class.
* `TauCeti.ModuleWithInvolution.symmetricPairingCoeff`: the coefficients `φ_s` of an element of
  `Hom_R(K, DK)^{hC₂}`.
* `TauCeti.ModuleWithInvolution.formPairing`: the pairing of degree `0` given by a form on the terms
  of degree `0`.
* `Homotopy.pairingComplexMap`, `HomotopyEquiv.pairingComplex`: the pullback of pairings along
  homotopies and homotopy equivalences.
* `Homotopy.pairingSquare`: the family of degree `2` whose boundary is the failure of the homotopy
  `Homotopy.pairingComplexMap` to commute with transposition.
* `Homotopy.symmetricPairingComplexMap`, `HomotopyEquiv.symmetricPairingComplex`: the pullback of
  elements of `Hom_R(K, DK)^{hC₂}` along homotopies and homotopy equivalences.

## Main results

* `TauCeti.ModuleWithInvolution.pairingTranspose_comp_pairingTranspose`: transposition is an
  involution.
* `TauCeti.ModuleWithInvolution.pairingTranspose_f_add_pairingTranspose_f`,
  `TauCeti.ModuleWithInvolution.pairingComplex_d_add_pairingTranspose_f_eq_zero`: `b + T b` is fixed
  by the transposition `T`, and closed if `b` is.
* `TauCeti.ModuleWithInvolution.pairingComplexMap_comp_pairingTranspose`: transposition commutes
  with pullbacks.
* `TauCeti.ModuleWithInvolution.isZero_pairingComplex_X`: there are no nonzero pairings in degrees
  where one of the two terms always vanishes.
* `TauCeti.ModuleWithInvolution.pairingComplexMap_formPairing`: the pullback of the pairing given by
  a form is given by the pullback of the form.
* `TauCeti.ModuleWithInvolution.symmetricPairingComplex_d_coeff_zero_apply`,
  `TauCeti.ModuleWithInvolution.symmetricPairingComplex_d_coeff_succ_apply`: the differential of
  `Hom_R(K, DK)^{hC₂}` on elements.
* `Homotopy.symmetricPairingComplexMap_hom_coeff_zero_apply`,
  `Homotopy.symmetricPairingComplexMap_hom_coeff_succ_apply`: the homotopy of maps of homotopy
  fixed points on elements.
* `TauCeti.ModuleWithInvolution.quasiIso_symmetricPairingComplexMap`: a homotopy equivalence
  induces a quasi-isomorphism of homotopy fixed points, and
  `TauCeti.ModuleWithInvolution.quasiIso_symmetricPairingComplexMap_formDualComplexMap` its
  instance for dual complexes.

## Implementation notes

The pairings of degree `n` are indexed by pairs of degrees `p`, `q` together with a proof of
`p + q + n = 0`, lifted to a type so that they form an abelian group. This avoids transporting
terms between propositionally equal degrees when the two variables are exchanged. The terms of the
complex are exposed so that its elements can be applied as pairings.

Mathlib's `CochainComplex.HomComplex` is the Hom complex of cochain complexes in a preadditive
category. The complex here is indexed homologically, like the dual complex
`TauCeti.ModuleWithInvolution.formDualComplex` and the homotopy fixed points
`ChainComplex.homotopyFixedPoints` it is used with, and it records a map `K → DL` by its values as
a pairing, so that transposition is defined without inverting the bidual map.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the complex `Hom_R(C^(n-*), C)`, its transposition `T`, the
  `Q`-groups and their homotopy invariance).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M)

section Pairings

variable (K L : ChainComplex (ModuleCat.{v} R) ℤ)

/-- The **pairings of degree `n`** of `K` with `L`: for every pair of degrees `p`, `q` with
`p + q + n = 0`, an `R`-linear map `K_p → D(L_q)`. -/
abbrev Pairings (n : ℤ) : Type v :=
  (p q : ℤ) → PLift (p + q + n = 0) → (K.X p →ₗ[R] J.FormDual (L.X q))

/-- The differential of the complex of pairings, from degree `n` to degree `m`: on a pairing `f`
it is `(d f)(x, y) = (-1)^q f (x, d y) + (-1)^(p + q) f (d x, y)` for `x` of degree `p` and `y` of
degree `q`. It vanishes unless `m + 1 = n`. -/
def pairingD (n m : ℤ) : J.Pairings K L n →+ J.Pairings K L m where
  toFun f p q _ :=
    q.negOnePow • (J.formDualMap (L.d q (-p - n)).hom ∘ₗ f p (-p - n) ⟨by omega⟩) +
      (p + q).negOnePow • (f (-q - n) q ⟨by omega⟩ ∘ₗ (K.d p (-q - n)).hom)
  map_zero' := by ext; simp
  map_add' _ _ := by
    ext
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Units.smul_def]
    simp [smul_add]
    abel

/-- The differential of pairings evaluated at `x` of degree `p` and `y` of degree `q`. -/
theorem pairingD_apply (n m : ℤ) (f : J.Pairings K L n) (p q : ℤ) (h : p + q + m = 0)
    (x : K.X p) (y : L.X q) :
    J.pairingD K L n m f p q ⟨h⟩ x y =
      q.negOnePow • f p (-p - n) ⟨by omega⟩ x ((L.d q (-p - n)).hom y) +
        (p + q).negOnePow • f (-q - n) q ⟨by omega⟩ ((K.d p (-q - n)).hom x) y := by
  simp [pairingD, Units.smul_def]

variable {J K L}

/-- The values of a pairing at elements given by a family of maps indexed by the first degree do
not depend on how that degree is written. -/
private lemma pairing_congr_left {n : ℤ} (f : J.Pairings K L n) {A : Type*}
    (u : (a : ℤ) → A → K.X a) {a a' b : ℤ} (ha : a = a') (h : a + b + n = 0)
    (h' : a' + b + n = 0) (x : A) (y : L.X b) :
    f a b ⟨h⟩ (u a x) y = f a' b ⟨h'⟩ (u a' x) y := by
  subst ha
  rfl

/-- The values of a pairing at elements given by a family of maps indexed by the second degree do
not depend on how that degree is written. -/
private lemma pairing_congr_right {n : ℤ} (f : J.Pairings K L n) {B : Type*}
    (w : (b : ℤ) → B → L.X b) {a b b' : ℤ} (hb : b = b') (h : a + b + n = 0)
    (h' : a + b' + n = 0) (x : K.X a) (y : B) :
    f a b ⟨h⟩ x (w b y) = f a b' ⟨h'⟩ x (w b' y) := by
  subst hb
  rfl

variable (J K L) in
/-- The differential of pairings vanishes between degrees that are not adjacent. -/
private lemma pairingD_eq_zero {n m : ℤ} (hnm : ¬(down ℤ).Rel n m) : J.pairingD K L n m = 0 := by
  simp only [down_Rel] at hnm
  ext f p q ⟨h⟩ x y
  rw [pairingD_apply, K.shape p (-q - n) (by simp only [down_Rel]; omega),
    L.shape q (-p - n) (by simp only [down_Rel]; omega)]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero, zero_apply,
    Pi.zero_apply]

variable (J K L) in
/-- The differential of pairings squares to zero. -/
private lemma pairingD_comp_pairingD {n m l : ℤ} (hnm : (down ℤ).Rel n m)
    (hml : (down ℤ).Rel m l) : (J.pairingD K L m l).comp (J.pairingD K L n m) = 0 := by
  simp only [down_Rel] at hnm hml
  subst hnm hml
  ext f p q ⟨h⟩ x y
  simp only [AddMonoidHom.comp_apply, pairingD_apply, d_comp_d_apply, map_zero, zero_apply,
    smul_zero, zero_add, add_zero, smul_smul, ← Int.negOnePow_add]
  -- The two remaining terms are the values of `f` on `(d x, d y)`, with opposite signs.
  rw [pairing_congr_left f (fun a ↦ (K.d p a).hom)
      (show -q - (l + 1) = -(-p - (l + 1)) - (l + 1 + 1) by omega) _ (by omega),
    pairing_congr_right f (fun b ↦ (L.d q b).hom)
      (show -(-q - (l + 1)) - (l + 1 + 1) = -p - (l + 1) by omega) _ (by omega),
    show p + q + q = q + (p + (-p - (l + 1))) + 1 by omega, Int.negOnePow_succ]
  simp only [Units.neg_smul, add_neg_cancel, Pi.zero_apply, LinearMap.zero_apply, zero_apply]

end Pairings

/-! ### The complex of pairings -/

variable (K L : ChainComplex (ModuleCat.{v} R) ℤ)

-- The definition is exposed so that the elements of its terms can be applied as pairings.
/-- The **complex of pairings** `Hom_R(K, DL)` of two chain complexes of left `R`-modules, with
coefficients in the module with involution `J`: in degree `n` the pairings of degree `n`, with
differential `(d f)(x, y) = (-1)^q f (x, d y) + (-1)^(p + q) f (d x, y)` for `x` of degree `p` and
`y` of degree `q`. -/
@[expose] def pairingComplex : ChainComplex AddCommGrpCat.{v} ℤ where
  X n := AddCommGrpCat.of (J.Pairings K L n)
  d n m := AddCommGrpCat.ofHom (J.pairingD K L n m)
  -- The proofs are tactic blocks, which may use private lemmas although the definition is exposed.
  shape _ _ hnm := by exact AddCommGrpCat.hom_ext (J.pairingD_eq_zero K L hnm)
  d_comp_d' _ _ _ hnm hml := by exact AddCommGrpCat.hom_ext (J.pairingD_comp_pairingD K L hnm hml)

variable {J K L} {K' L' K'' L'' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **The differential of the complex of pairings.** For `x` of degree `p` and `y` of degree `q`,
`(d f)(x, y) = (-1)^q f (x, d y) + (-1)^(p + q) f (d x, y)`. -/
@[simp]
theorem pairingComplex_d_apply (n m : ℤ) (f : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : p + q + m = 0) (x : K.X p) (y : L.X q) :
    ((J.pairingComplex K L).d n m).hom f p q ⟨h⟩ x y =
      q.negOnePow • f p (-p - n) ⟨by omega⟩ x ((L.d q (-p - n)).hom y) +
        (p + q).negOnePow • f (-q - n) q ⟨by omega⟩ ((K.d p (-q - n)).hom x) y :=
  pairingD_apply J K L n m f p q h x y

/-- Two pairings of the same degree are equal when all their values are. -/
@[ext]
theorem pairingComplex_X_ext {n : ℤ} {f g : (J.pairingComplex K L).X n}
    (h : ∀ (p q : ℤ) (h : p + q + n = 0) (x : K.X p) (y : L.X q),
      f p q ⟨h⟩ x y = g p q ⟨h⟩ x y) : f = g :=
  funext fun p ↦ funext fun q ↦ funext fun ⟨h'⟩ ↦
    LinearMap.ext fun x ↦ FormDual.ext fun y ↦ h p q h' x y

/-- There are no nonzero pairings of degree `n` of `K` with `L` if, for all degrees `p` and `q` with
`p + q + n = 0`, one of `K_p` and `L_q` vanishes. -/
theorem isZero_pairingComplex_X {n : ℤ}
    (h : ∀ p q : ℤ, p + q + n = 0 → IsZero (K.X p) ∨ IsZero (L.X q)) :
    IsZero ((J.pairingComplex K L).X n) := by
  have : Subsingleton ((J.pairingComplex K L).X n) := ⟨fun f g ↦ pairingComplex_X_ext
    fun p q hpq x y ↦ by
      obtain h | h := h p q hpq
      · have := ModuleCat.subsingleton_of_isZero h
        simp [Subsingleton.elim x 0]
      · have := ModuleCat.subsingleton_of_isZero h
        simp [Subsingleton.elim y 0]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Pairings of the same degree are added valuewise. -/
@[simp]
theorem pairingComplex_X_add_apply {n : ℤ} (f g : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : PLift (p + q + n = 0)) : (f + g) p q h = f p q h + g p q h :=
  rfl

/-- The zero pairing vanishes everywhere. -/
@[simp]
theorem pairingComplex_X_zero_apply {n : ℤ} (p q : ℤ) (h : PLift (p + q + n = 0)) :
    (0 : (J.pairingComplex K L).X n) p q h = 0 :=
  rfl

/-- Pairings of the same degree are negated valuewise. -/
@[simp]
theorem pairingComplex_X_neg_apply {n : ℤ} (f : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : PLift (p + q + n = 0)) : (-f) p q h = -f p q h :=
  rfl

/-- Pairings of the same degree are subtracted valuewise. -/
@[simp]
theorem pairingComplex_X_sub_apply {n : ℤ} (f g : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : PLift (p + q + n = 0)) : (f - g) p q h = f p q h - g p q h :=
  rfl

/-- Integer multiples of pairings are taken valuewise. Multiples by signs `Units ℤ` reduce to this
through `Units.smul_def`. -/
@[simp]
theorem pairingComplex_X_zsmul_apply {n : ℤ} (k : ℤ) (f : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : PLift (p + q + n = 0)) : (k • f) p q h = k • f p q h :=
  rfl

/-- Transporting a pairing along an equality of degrees does not change its values. -/
@[simp]
theorem pairingComplex_XIsoOfEq_hom_apply {n n' : ℤ} (h : n = n') (f : (J.pairingComplex K L).X n)
    (p q : ℤ) (hpq : p + q + n' = 0) :
    ((J.pairingComplex K L).XIsoOfEq h).hom.hom f p q ⟨hpq⟩ = f p q ⟨by omega⟩ := by
  subst h
  rfl

/-- The values of a pairing do not depend on how its degrees are written. -/
@[simp]
theorem pairingComplex_X_apply_XIsoOfEq {n : ℤ} (f : (J.pairingComplex K L).X n) {a a' b b' : ℤ}
    (ha : a = a') (hb : b = b') (h : a' + b' + n = 0) (x : K.X a) (y : L.X b) :
    f a' b' ⟨h⟩ ((K.XIsoOfEq ha).hom.hom x) ((L.XIsoOfEq hb).hom.hom y) =
      f a b ⟨by omega⟩ x y := by
  subst ha hb
  simp

/-- The differential of the complex of pairings, as an identity of linear maps in which the degrees
`p'` and `q'` of the two terms may be written in any form. -/
theorem pairingComplex_d_eq {n m : ℤ} (f : (J.pairingComplex K L).X n) {p q p' q' : ℤ}
    (h : p + q + m = 0) (hp : p' + q + n = 0) (hq : p + q' + n = 0) :
    ((J.pairingComplex K L).d n m).hom f p q ⟨h⟩ =
      q.negOnePow • (J.formDualMap (L.d q q').hom ∘ₗ f p q' ⟨hq⟩) +
        (p + q).negOnePow • (f p' q ⟨hp⟩ ∘ₗ (K.d p p').hom) := by
  obtain rfl : p' = -q - n := by omega
  obtain rfl : q' = -p - n := by omega
  ext x y
  simp [Units.smul_def]

/-! ### Pullback of pairings -/

variable (J) in
/-- Pulling back pairings along a pair of maps, in degree `n`. -/
private def pairingMapHom (φ : K' ⟶ K) (ψ : L' ⟶ L) (n : ℤ) :
    J.Pairings K L n →+ J.Pairings K' L' n where
  toFun f p q h := J.formDualMap (ψ.f q).hom ∘ₗ f p q h ∘ₗ (φ.f p).hom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma pairingMapHom_apply (φ : K' ⟶ K) (ψ : L' ⟶ L) (n : ℤ) (f : J.Pairings K L n)
    (p q : ℤ) (h : p + q + n = 0) (x : K'.X p) (y : L'.X q) :
    J.pairingMapHom φ ψ n f p q ⟨h⟩ x y = f p q ⟨h⟩ ((φ.f p).hom x) ((ψ.f q).hom y) := by
  simp [pairingMapHom]

variable (J) in
private lemma pairingD_comp_pairingMapHom (φ : K' ⟶ K) (ψ : L' ⟶ L) (n m : ℤ) :
    (J.pairingD K' L' n m).comp (J.pairingMapHom φ ψ n) =
      (J.pairingMapHom φ ψ m).comp (J.pairingD K L n m) := by
  ext f p q ⟨h⟩ x y
  simp only [AddMonoidHom.comp_apply, pairingD_apply, pairingMapHom_apply,
    ← Hom.comm_apply]

variable (J) in
/-- The **pullback of pairings** along chain maps `φ : K' ⟶ K` and `ψ : L' ⟶ L`, sending a pairing
`f` of `K` with `L` to the pairing `(x, y) ↦ f (φ x, ψ y)` of `K'` with `L'`. -/
def pairingComplexMap (φ : K' ⟶ K) (ψ : L' ⟶ L) :
    J.pairingComplex K L ⟶ J.pairingComplex K' L' where
  f n := AddCommGrpCat.ofHom (J.pairingMapHom φ ψ n)
  comm' n m _ := AddCommGrpCat.hom_ext (J.pairingD_comp_pairingMapHom φ ψ n m)

/-- The pullback of a pairing `f` along `φ` and `ψ` is `(x, y) ↦ f (φ x, ψ y)`. -/
@[simp]
theorem pairingComplexMap_f_apply (φ : K' ⟶ K) (ψ : L' ⟶ L) (n : ℤ)
    (f : (J.pairingComplex K L).X n) (p q : ℤ) (h : p + q + n = 0) (x : K'.X p) (y : L'.X q) :
    ((J.pairingComplexMap φ ψ).f n).hom f p q ⟨h⟩ x y =
      f p q ⟨h⟩ ((φ.f p).hom x) ((ψ.f q).hom y) :=
  pairingMapHom_apply φ ψ n f p q h x y

variable (J K L) in
/-- Pulling back along identities is the identity. -/
@[simp]
theorem pairingComplexMap_id : J.pairingComplexMap (𝟙 K) (𝟙 L) = 𝟙 _ := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

variable (J) in
/-- Pulling back along the zero map in the first variable is zero. -/
@[simp]
theorem pairingComplexMap_zero_left (ψ : L' ⟶ L) :
    J.pairingComplexMap (0 : K' ⟶ K) ψ = 0 := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

variable (J) in
/-- Pulling back along the zero map in the second variable is zero. -/
@[simp]
theorem pairingComplexMap_zero_right (φ : K' ⟶ K) :
    J.pairingComplexMap φ (0 : L' ⟶ L) = 0 := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

/-- Pulling back pairings is additive in the first variable. -/
@[simp]
theorem pairingComplexMap_add_left (φ φ' : K' ⟶ K) (ψ : L' ⟶ L) :
    J.pairingComplexMap (φ + φ') ψ = J.pairingComplexMap φ ψ + J.pairingComplexMap φ' ψ := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

/-- Pulling back pairings is additive in the second variable. -/
@[simp]
theorem pairingComplexMap_add_right (φ : K' ⟶ K) (ψ ψ' : L' ⟶ L) :
    J.pairingComplexMap φ (ψ + ψ') = J.pairingComplexMap φ ψ + J.pairingComplexMap φ ψ' := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

/-- Pulling back along composites is the composite of the pullbacks, in the opposite order. -/
@[simp, reassoc]
theorem pairingComplexMap_comp (φ : K'' ⟶ K') (φ' : K' ⟶ K) (ψ : L'' ⟶ L') (ψ' : L' ⟶ L) :
    J.pairingComplexMap (φ ≫ φ') (ψ ≫ ψ') =
      J.pairingComplexMap φ' ψ' ≫ J.pairingComplexMap φ ψ := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

/-- Pulling back a class of pairings twice is pulling it back along the composites. -/
theorem homologyMap_pairingComplexMap_comp_apply (φ : K'' ⟶ K') (φ' : K' ⟶ K) (ψ : L'' ⟶ L')
    (ψ' : L' ⟶ L) {n : ℤ} (c : (J.pairingComplex K L).homology n) :
    (homologyMap (J.pairingComplexMap φ ψ) n).hom
        ((homologyMap (J.pairingComplexMap φ' ψ') n).hom c) =
      (homologyMap (J.pairingComplexMap (φ ≫ φ') (ψ ≫ ψ')) n).hom c := by
  rw [pairingComplexMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply]

/-! ### Transposition -/

variable (J K L) in
/-- Transposition of pairings in degree `n`. -/
private def transposeHom (n : ℤ) : J.Pairings K L n →+ J.Pairings L K n where
  toFun f p q h := (p * q).negOnePow • J.formTranspose (f q p ⟨by have := h.down; omega⟩)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [smul_add]

private lemma transposeHom_apply (n : ℤ) (f : J.Pairings K L n) (p q : ℤ) (h : p + q + n = 0)
    (y : L.X p) (x : K.X q) :
    J.transposeHom K L n f p q ⟨h⟩ y x = (p * q).negOnePow • J (f q p ⟨by omega⟩ x y) := by
  simp [transposeHom, Units.smul_def]

variable (J K L) in
private lemma pairingD_comp_transposeHom (n m : ℤ) (hnm : (down ℤ).Rel n m) :
    (J.pairingD L K n m).comp (J.transposeHom K L n) =
      (J.transposeHom K L m).comp (J.pairingD K L n m) := by
  simp only [down_Rel] at hnm
  ext f p q ⟨h⟩ y x
  simp only [AddMonoidHom.comp_apply, pairingD_apply, transposeHom_apply, map_add,
    map_zsmul_unit, smul_add, smul_smul, ← Int.negOnePow_add]
  -- The two terms are exchanged, and their signs agree modulo `2` since `m + 1 = n` and
  -- `p + q + m = 0`.
  subst hnm
  obtain rfl : m = -p - q := by omega
  rw [add_comm]
  congr 2 <;> rw [Int.negOnePow_eq_iff]
  · exact ⟨0, by ring⟩
  · exact ⟨-p, by ring⟩

variable (J K L) in
/-- The **transposition** of pairings, sending a pairing `f` of `K` with `L` to the pairing
`(y, x) ↦ (-1)^(p q) J (f (x, y))` of `L` with `K`, for `x` of degree `p` and `y` of degree `q`.
-/
def pairingTranspose : J.pairingComplex K L ⟶ J.pairingComplex L K where
  f n := AddCommGrpCat.ofHom (J.transposeHom K L n)
  comm' n m hnm := AddCommGrpCat.hom_ext (pairingD_comp_transposeHom J K L n m hnm)

/-- The transposition of `f` is `(y, x) ↦ (-1)^(p q) J (f (x, y))`. -/
@[simp]
theorem pairingTranspose_f_apply (n : ℤ) (f : (J.pairingComplex K L).X n) (p q : ℤ)
    (h : p + q + n = 0) (y : L.X p) (x : K.X q) :
    ((J.pairingTranspose K L).f n).hom f p q ⟨h⟩ y x =
      (p * q).negOnePow • J (f q p ⟨by omega⟩ x y) :=
  transposeHom_apply n f p q h y x

variable (J K L) in
/-- **Transposition is an involution.** -/
@[reassoc (attr := simp)]
theorem pairingTranspose_comp_pairingTranspose :
    J.pairingTranspose K L ≫ J.pairingTranspose L K = 𝟙 _ := by
  ext n : 1
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ ?_)
  simp [mul_comm q p, Units.smul_def, smul_smul]

/-- For a pairing `b` of `K` with itself, `b + T b` is fixed by the transposition `T`. -/
theorem pairingTranspose_f_add_pairingTranspose_f {n : ℤ} (b : (J.pairingComplex K K).X n) :
    ((J.pairingTranspose K K).f n).hom (b + ((J.pairingTranspose K K).f n).hom b) =
      b + ((J.pairingTranspose K K).f n).hom b := by
  rw [map_add, ← AddCommGrpCat.comp_apply,
    f_comp_f_of_comp_eq_id (J.pairingTranspose_comp_pairingTranspose K K), AddCommGrpCat.id_apply,
    add_comm]

/-- For a closed pairing `b` of `K` with itself, the pairing `b + T b` is closed. -/
theorem pairingComplex_d_add_pairingTranspose_f_eq_zero {n m : ℤ} {b : (J.pairingComplex K K).X n}
    (hb : ((J.pairingComplex K K).d n m).hom b = 0) :
    ((J.pairingComplex K K).d n m).hom (b + ((J.pairingTranspose K K).f n).hom b) = 0 := by
  rw [map_add, hb, zero_add, ← AddCommGrpCat.comp_apply, Hom.comm, AddCommGrpCat.comp_apply, hb,
    map_zero]

/-- Transposition commutes with the pullback of pairings. -/
@[reassoc]
theorem pairingComplexMap_comp_pairingTranspose (φ : K' ⟶ K) (ψ : L' ⟶ L) :
    J.pairingComplexMap φ ψ ≫ J.pairingTranspose K' L' =
      J.pairingTranspose K L ≫ J.pairingComplexMap ψ φ := by
  ext n : 1
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ pairingComplex_X_ext
    fun p q h x y ↦ by simp)

/-! ### Pairings given by a form in degree zero -/

variable (J K L) in
/-- The pairing of degree `0` of `K` with `L` given by the form `b` on their terms of degree `0`,
and by zero in the other degrees. -/
def formPairing (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) : (J.pairingComplex K L).X 0 := fun p q h ↦
  if hp : p = 0 then
    J.formDualMap (L.XIsoOfEq (show q = 0 by have := h.down; omega)).hom.hom ∘ₗ b ∘ₗ
      (K.XIsoOfEq hp).hom.hom
  else 0

/-- In degrees `(0, 0)` the pairing given by `b` is `b`. -/
@[simp]
theorem formPairing_apply (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) (h : (0 : ℤ) + 0 + 0 = 0)
    (x : K.X 0) (y : L.X 0) : J.formPairing K L b 0 0 ⟨h⟩ x y = b x y := by
  simp [formPairing]

/-- In degrees `p = 0` and `q = 0`, which need not be written as `0`, the pairing given by `b` is
`b`. -/
theorem formPairing_apply_of_eq (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) {p q : ℤ} (hp : p = 0)
    (hq : q = 0) (h : p + q + 0 = 0) (x : K.X p) (y : L.X q) :
    J.formPairing K L b p q ⟨h⟩ x y =
      b ((K.XIsoOfEq hp).hom.hom x) ((L.XIsoOfEq hq).hom.hom y) := by
  subst hp hq
  rw [formPairing_apply]
  simp

/-- Outside degrees `(0, 0)` the pairing given by `b` vanishes. -/
theorem formPairing_eq_zero (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) {p q : ℤ}
    (h : p + q + 0 = 0) (hp : p ≠ 0) : J.formPairing K L b p q ⟨h⟩ = 0 := by
  simp [formPairing, hp]

/-- The transpose of the pairing given by `b` is the pairing given by the transpose of `b`. -/
@[simp]
theorem pairingTranspose_formPairing (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) :
    ((J.pairingTranspose K L).f 0).hom (J.formPairing K L b) =
      J.formPairing L K (J.formTranspose b) := by
  refine pairingComplex_X_ext fun p q h x y ↦ ?_
  rw [pairingTranspose_f_apply]
  by_cases hp : p = 0
  · obtain rfl : q = 0 := by omega
    subst hp
    rw [formPairing_apply, formPairing_apply, formTranspose_apply]
    simp
  · rw [formPairing_eq_zero b _ (show q ≠ 0 by omega), formPairing_eq_zero _ _ hp]
    simp

/-- The pairing given by a sum of forms is the sum of the pairings. -/
@[simp]
theorem formPairing_add (b b' : K.X 0 →ₗ[R] J.FormDual (L.X 0)) :
    J.formPairing K L (b + b') = J.formPairing K L b + J.formPairing K L b' := by
  refine pairingComplex_X_ext fun p q h x y ↦ ?_
  rw [pairingComplex_X_add_apply, LinearMap.add_apply, add_apply]
  by_cases hp : p = 0
  · obtain rfl : q = 0 := by omega
    subst hp
    iterate 3 rw [formPairing_apply]
    simp
  · simp [formPairing_eq_zero _ _ hp]

/-- The pullback of the pairing given by a form `b` along chain maps `φ` and `ψ` is the pairing
given by the pullback of `b` along their components in degree `0`. -/
@[simp]
theorem pairingComplexMap_formPairing (φ : K' ⟶ K) (ψ : L' ⟶ L)
    (b : K.X 0 →ₗ[R] J.FormDual (L.X 0)) :
    ((J.pairingComplexMap φ ψ).f 0).hom (J.formPairing K L b) =
      J.formPairing K' L' (J.formDualMap (ψ.f 0).hom ∘ₗ b ∘ₗ (φ.f 0).hom) := by
  refine pairingComplex_X_ext fun p q h x y ↦ ?_
  rw [pairingComplexMap_f_apply]
  by_cases hp : p = 0
  · obtain rfl : q = 0 := by omega
    subst hp
    rw [formPairing_apply, formPairing_apply]
    simp
  · simp [formPairing_eq_zero _ _ hp]

/-- The pairing given by a form `b` which vanishes on boundaries is closed. -/
theorem d_formPairing_eq_zero (b : K.X 0 →ₗ[R] J.FormDual (L.X 0))
    (hK : ∀ x y, b ((K.d 1 0).hom x) y = 0) (hL : ∀ x y, b x ((L.d 1 0).hom y) = 0) (m : ℤ) :
    ((J.pairingComplex K L).d 0 m).hom (J.formPairing K L b) = 0 := by
  by_cases hm : (down ℤ).Rel 0 m
  · simp only [down_Rel] at hm
    refine pairingComplex_X_ext fun p q h x y ↦ ?_
    have h₁ (hq' : p + (-p - 0) + 0 = 0) :
        J.formPairing K L b p (-p - 0) ⟨hq'⟩ x ((L.d q (-p - 0)).hom y) = 0 := by
      by_cases hp : p = 0
      · obtain rfl : q = 1 := by omega
        rw [formPairing_apply_of_eq b hp (by omega), ← ModuleCat.comp_apply,
          L.d_comp_XIsoOfEq_hom]
        exact hL _ _
      · rw [formPairing_eq_zero b _ hp, LinearMap.zero_apply, zero_apply]
    have h₂ (hp' : -q - 0 + q + 0 = 0) :
        J.formPairing K L b (-q - 0) q ⟨hp'⟩ ((K.d p (-q - 0)).hom x) y = 0 := by
      by_cases hq : q = 0
      · obtain rfl : p = 1 := by omega
        rw [formPairing_apply_of_eq b (by omega) hq, ← ModuleCat.comp_apply,
          K.d_comp_XIsoOfEq_hom]
        exact hK _ _
      · rw [formPairing_eq_zero b _ (by omega), LinearMap.zero_apply, zero_apply]
    rw [pairingComplex_d_apply, h₁, h₂, smul_zero, smul_zero, add_zero,
      pairingComplex_X_zero_apply, LinearMap.zero_apply, zero_apply]
  · rw [(J.pairingComplex K L).shape _ _ hm, AddCommGrpCat.zero_apply]

/-! ### Homotopy invariance -/

variable (J L) in
/-- The homotopy between the pullbacks of pairings along homotopic maps of the first complex, from
degree `i` to degree `j = i + 1`: it sends `f` to `(x, y) ↦ (-1)ⁱ f (h x, y)`. -/
private def leftHomotopyHom {φ₁ φ₂ : K' ⟶ K} (h : Homotopy φ₁ φ₂) (i j : ℤ) (hij : i + 1 = j) :
    (J.pairingComplex K L).X i ⟶ (J.pairingComplex K' L).X j :=
  AddCommGrpCat.ofHom
    { toFun f p q hpq := i.negOnePow •
        (f (p + 1) q ⟨by have := hpq.down; omega⟩ ∘ₗ (h.hom p (p + 1)).hom)
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [smul_add] }

private lemma leftHomotopyHom_apply {φ₁ φ₂ : K' ⟶ K} (h : Homotopy φ₁ φ₂) (i j : ℤ)
    (hij : i + 1 = j) (f : (J.pairingComplex K L).X i) (p q : ℤ) (hpq : p + q + j = 0)
    (x : K'.X p) (y : L.X q) :
    (J.leftHomotopyHom L h i j hij).hom f p q ⟨hpq⟩ x y =
      i.negOnePow • f (p + 1) q ⟨by omega⟩ ((h.hom p (p + 1)).hom x) y :=
  rfl

/-- Pulling back along `φ₁` in the first variable is pulling back along `φ₂` plus the
null-homotopic map given by a homotopy from `φ₁` to `φ₂`. -/
private lemma pairingComplexMap_eq_nullHomotopicMap'_add {φ₁ φ₂ : K' ⟶ K} (h : Homotopy φ₁ φ₂) :
    J.pairingComplexMap φ₁ (𝟙 L) =
      Homotopy.nullHomotopicMap' (J.leftHomotopyHom L h) +
        J.pairingComplexMap φ₂ (𝟙 L) := by
  ext n : 1
  rw [HomologicalComplex.add_f_apply,
    Homotopy.nullHomotopicMap'_f (show (down ℤ).Rel (n + 1) n by simp)
      (show (down ℤ).Rel n (n - 1) by simp)]
  ext f p q hpq x y
  simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    pairingComplex_X_add_apply, LinearMap.add_apply, add_apply, pairingComplexMap_f_apply,
    pairingComplex_d_apply, leftHomotopyHom_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_apply]
  rw [-- The two terms in `f (h x, d y)` are written with the same degrees.
    pairing_congr_right f (fun b ↦ (L.d q b).hom) (show -(p + 1) - n = -p - (n + 1) by omega) _
      (by omega),
    -- The terms in `f (d h x, y)` and `f (h d x, y)` are written in degree `p`.
    pairing_congr_left f (fun a z ↦ (K.d (p + 1) a).hom ((h.hom p (p + 1)).hom z))
      (show -q - n = p by omega) _ hpq,
    pairing_congr_left f (fun a z ↦ (h.hom (-q - (n + 1)) a).hom ((K'.d p (-q - (n + 1))).hom z))
      (show -q - (n + 1) + 1 = p by omega) _ hpq,
    h.comm p, dNext_eq _ (show (down ℤ).Rel p (-q - (n + 1)) by simp only [down_Rel]; omega),
    prevD_eq _ (show (down ℤ).Rel (p + 1) p by simp)]
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, add_apply, smul_add, smul_smul, ← Int.negOnePow_add]
  -- The terms in `f (h x, d y)` cancel, and the others have sign `1`.
  rw [show (n - 1 + (p + 1 + q)).negOnePow = 1 by rw [show n - 1 + (p + 1 + q) = 0 by omega,
      Int.negOnePow_zero],
    show (p + q + n).negOnePow = 1 by rw [hpq, Int.negOnePow_zero],
    show (n - 1 + q).negOnePow = -(q + n).negOnePow by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]; exact ⟨-1, by ring⟩]
  simp only [one_smul, Units.neg_smul]
  abel

variable (J L) in
/-- Pullbacks of pairings along homotopic maps of the first complex are homotopic. -/
private def leftHomotopy {φ₁ φ₂ : K' ⟶ K} (h : Homotopy φ₁ φ₂) :
    Homotopy (J.pairingComplexMap φ₁ (𝟙 L)) (J.pairingComplexMap φ₂ (𝟙 L)) :=
  (Homotopy.ofEq (pairingComplexMap_eq_nullHomotopicMap'_add h)).trans <|
    ((Homotopy.nullHomotopy' _).add (Homotopy.refl _)).trans (Homotopy.ofEq (zero_add _))

variable (J K) in
/-- Pullbacks of pairings along homotopic maps of the second complex are homotopic: this follows
from the first variable by transposition. -/
private def rightHomotopy {ψ₁ ψ₂ : L' ⟶ L} (h : Homotopy ψ₁ ψ₂) :
    Homotopy (J.pairingComplexMap (𝟙 K) ψ₁) (J.pairingComplexMap (𝟙 K) ψ₂) :=
  have e (ψ : L' ⟶ L) : J.pairingComplexMap (𝟙 K) ψ =
      J.pairingTranspose K L ≫ J.pairingComplexMap ψ (𝟙 K) ≫ J.pairingTranspose L' K := by
    rw [← pairingComplexMap_comp_pairingTranspose_assoc, pairingTranspose_comp_pairingTranspose,
      Category.comp_id]
  (J.leftHomotopy K h).compLeftRightOfEq _ _ (e ψ₁) (e ψ₂)

/-- The components of the homotopy between pullbacks along homotopic maps of the first complex. -/
private lemma leftHomotopy_hom_apply {φ₁ φ₂ : K' ⟶ K} (h : Homotopy φ₁ φ₂) {i j : ℤ}
    (hij : i + 1 = j) (f : (J.pairingComplex K L).X i) (p q : ℤ) (hpq : p + q + j = 0)
    (x : K'.X p) (y : L.X q) :
    ((J.leftHomotopy L h).hom i j).hom f p q ⟨hpq⟩ x y =
      i.negOnePow • f (p + 1) q ⟨by omega⟩ ((h.hom p (p + 1)).hom x) y := by
  simp only [leftHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
    Homotopy.nullHomotopy'_hom, Homotopy.refl_hom, down_Rel, hij, ↓reduceDIte, Pi.zero_apply,
    zero_add, add_zero, leftHomotopyHom_apply]

/-- The components of the homotopy between pullbacks along homotopic maps of the second complex.
-/
private lemma rightHomotopy_hom_apply {ψ₁ ψ₂ : L' ⟶ L} (h : Homotopy ψ₁ ψ₂) {i j : ℤ}
    (hij : i + 1 = j) (f : (J.pairingComplex K L).X i) (p q : ℤ) (hpq : p + q + j = 0)
    (x : K.X p) (y : L'.X q) :
    ((J.rightHomotopy K h).hom i j).hom f p q ⟨hpq⟩ x y =
      (i + p).negOnePow • f p (q + 1) ⟨by omega⟩ x ((h.hom q (q + 1)).hom y) := by
  simp only [rightHomotopy, Homotopy.compLeftRightOfEq_hom, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, pairingTranspose_f_apply, leftHomotopy_hom_apply _ hij,
    map_zsmul_unit, apply_apply, smul_smul, ← Int.negOnePow_add]
  -- The sign `(-1)^(p q + i + (q + 1) p)` is `(-1)^(i + p)`.
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨p * q, by ring⟩

/-- Pulling back along `φ` and `ψ` is pulling back along `ψ` in the second variable, then along `φ`
in the first. -/
private lemma pairingComplexMap_eq_comp (φ : K' ⟶ K) (ψ : L' ⟶ L) :
    J.pairingComplexMap φ ψ = J.pairingComplexMap (𝟙 K) ψ ≫ J.pairingComplexMap φ (𝟙 L') := by
  rw [← pairingComplexMap_comp, Category.comp_id, Category.id_comp]

end TauCeti.ModuleWithInvolution

namespace Homotopy

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K L K' L' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **The pullback of pairings along homotopies.** Homotopies from `φ₁` to `φ₂` and from `ψ₁` to
`ψ₂` give a homotopy between the pullbacks of pairings along `φ₁`, `ψ₁` and along `φ₂`, `ψ₂`. -/
def pairingComplexMap {φ₁ φ₂ : K' ⟶ K} {ψ₁ ψ₂ : L' ⟶ L} (h₁ : Homotopy φ₁ φ₂)
    (h₂ : Homotopy ψ₁ ψ₂) (J : TauCeti.ModuleWithInvolution R M) :
    Homotopy (J.pairingComplexMap φ₁ ψ₁) (J.pairingComplexMap φ₂ ψ₂) :=
  (Homotopy.ofEq (pairingComplexMap_eq_comp φ₁ ψ₁)).trans <|
    ((J.rightHomotopy K h₂).comp (J.leftHomotopy L' h₁)).trans
      (Homotopy.ofEq (pairingComplexMap_eq_comp φ₂ ψ₂).symm)

/-- **The components of the pullback of pairings along homotopies.** From degree `i` to degree
`j = i + 1`, it sends a pairing `f` to
`(x, y) ↦ (-1)^(i + p) f (φ₁ x, h₂ y) + (-1)^i f (h₁ x, ψ₂ y)`
for `x` of degree `p` and `y` of degree `q`. -/
theorem pairingComplexMap_hom_apply {φ₁ φ₂ : K' ⟶ K} {ψ₁ ψ₂ : L' ⟶ L} (h₁ : Homotopy φ₁ φ₂)
    (h₂ : Homotopy ψ₁ ψ₂) (J : TauCeti.ModuleWithInvolution R M) {i j : ℤ} (hij : i + 1 = j)
    (f : (J.pairingComplex K L).X i) (p q : ℤ) (h : p + q + j = 0) (x : K'.X p) (y : L'.X q) :
    ((h₁.pairingComplexMap h₂ J).hom i j).hom f p q ⟨h⟩ x y =
      (i + p).negOnePow • f p (q + 1) ⟨by omega⟩ ((φ₁.f p).hom x) ((h₂.hom q (q + 1)).hom y) +
        i.negOnePow • f (p + 1) q ⟨by omega⟩ ((h₁.hom p (p + 1)).hom x) ((ψ₂.f q).hom y) := by
  simp only [Homotopy.pairingComplexMap, trans_hom, ofEq_hom, comp_hom, Pi.zero_apply, zero_add,
    add_zero, AddCommGrpCat.hom_add, AddCommGrpCat.hom_comp, add_apply,
    AddMonoidHom.comp_apply, pairingComplex_X_add_apply, LinearMap.add_apply,
    pairingComplexMap_f_apply, leftHomotopy_hom_apply _ hij, rightHomotopy_hom_apply _ hij,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

end Homotopy

namespace HomotopyEquiv

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K L K' L' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **The pullback of pairings along homotopy equivalences** `K' ≃ K` and `L' ≃ L` is a homotopy
equivalence `Hom_R(K, DL) ≃ Hom_R(K', DL')`. -/
def pairingComplex (e₁ : HomotopyEquiv K' K) (e₂ : HomotopyEquiv L' L)
    (J : TauCeti.ModuleWithInvolution R M) :
    HomotopyEquiv (J.pairingComplex K L) (J.pairingComplex K' L') where
  hom := J.pairingComplexMap e₁.hom e₂.hom
  inv := J.pairingComplexMap e₁.inv e₂.inv
  homotopyHomInvId := (Homotopy.ofEq (pairingComplexMap_comp _ _ _ _).symm).trans <|
    (e₁.homotopyInvHomId.pairingComplexMap e₂.homotopyInvHomId J).trans
      (.ofEq (pairingComplexMap_id J K L))
  homotopyInvHomId := (Homotopy.ofEq (pairingComplexMap_comp _ _ _ _).symm).trans <|
    (e₁.homotopyHomInvId.pairingComplexMap e₂.homotopyHomInvId J).trans
      (.ofEq (pairingComplexMap_id J K' L'))

/-- The homotopy equivalence of complexes of pairings is the pullback along the forward maps. -/
@[simp]
theorem pairingComplex_hom (e₁ : HomotopyEquiv K' K) (e₂ : HomotopyEquiv L' L)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e₁.pairingComplex e₂ J).hom = J.pairingComplexMap e₁.hom e₂.hom :=
  (rfl)

/-- Its inverse is the pullback along the inverse maps. -/
@[simp]
theorem pairingComplex_inv (e₁ : HomotopyEquiv K' K) (e₂ : HomotopyEquiv L' L)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e₁.pairingComplex e₂ J).inv = J.pairingComplexMap e₁.inv e₂.inv :=
  (rfl)

end HomotopyEquiv

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {K K' K'' : ChainComplex (ModuleCat.{v} R) ℤ}

/-! ### Homotopy fixed points of the transposition -/

variable (K) in
/-- The **homotopy fixed points** `Hom_R(K, DK)^{hC₂}` of the transposition of pairings of a
chain complex `K` with itself, formed with the standard resolution of `ℤ` over `ℤ[C₂]`. For
`K = DC`, when the bidual map `C ⟶ DDC` is an isomorphism, its `n`-cycles correspond to Ranicki's
`n`-dimensional symmetric structures on `C`. It is an abbreviation, so that the API of homotopy
fixed points applies to it. -/
abbrev symmetricPairingComplex : ChainComplex AddCommGrpCat.{v} ℤ :=
  (J.pairingComplex K K).homotopyFixedPoints (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K)

variable (K) in
/-- The coefficient `φ_s` of an element `φ` of `Hom_R(K, DK)^{hC₂}` of degree `n`, a pairing of
degree `n + s`. It is an abbreviation, so that the API of the coefficients of homotopy fixed points
applies to it. -/
abbrev symmetricPairingCoeff (n : ℤ) (s : ℕ) :
    (J.symmetricPairingComplex K).X n ⟶ (J.pairingComplex K K).X (n + s) :=
  (J.pairingComplex K K).homotopyFixedPointsCoeff (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K) n s

variable {J} in
/-- **The differential of `Hom_R(K, DK)^{hC₂}` in position `0`** is the differential of the
underlying pairing: `(d φ)₀(x, y) = (-1)^q φ₀(x, d y) + (-1)^(p + q) φ₀(d x, y)` for `x` of degree
`p` and `y` of degree `q`. -/
theorem symmetricPairingComplex_d_coeff_zero_apply {n m : ℤ}
    (φ : (J.symmetricPairingComplex K).X n) {p q p' q' : ℤ} (h : p + q + (m + (0 : ℕ)) = 0)
    (hq' : p + q' + (n + (0 : ℕ)) = 0) (hp' : p' + q + (n + (0 : ℕ)) = 0) (x : K.X p) (y : K.X q) :
    (J.symmetricPairingCoeff K m 0).hom (((J.symmetricPairingComplex K).d n m).hom φ) p q ⟨h⟩ x y =
      q.negOnePow • (J.symmetricPairingCoeff K n 0).hom φ p q' ⟨hq'⟩ x ((K.d q q').hom y) +
        (p + q).negOnePow •
          (J.symmetricPairingCoeff K n 0).hom φ p' q ⟨hp'⟩ ((K.d p p').hom x) y := by
  obtain rfl : q' = -p - (n + (0 : ℕ)) := by omega
  obtain rfl : p' = -q - (n + (0 : ℕ)) := by omega
  rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPoints_d_coeff_zero,
    AddCommGrpCat.comp_apply, pairingComplex_d_apply]

variable {J} in
/-- **The differential of `Hom_R(K, DK)^{hC₂}` in position `s + 1`**, from degree `n` to degree
`m = n - 1`: for `x` of degree `p` and `y` of degree `q`, it is the differential of the pairing
`φ_{s + 1}` plus `(-1)^(n + s) (φ_s(x, y) + (-1)^(s + 1) (-1)^(p q) J (φ_s(y, x)))`. -/
theorem symmetricPairingComplex_d_coeff_succ_apply {n m : ℤ} (hnm : m + 1 = n) (s : ℕ)
    (φ : (J.symmetricPairingComplex K).X n) {p q p' q' : ℤ} (h : p + q + (m + (s + 1 : ℕ)) = 0)
    (hq' : p + q' + (n + (s + 1 : ℕ)) = 0) (hp' : p' + q + (n + (s + 1 : ℕ)) = 0)
    (x : K.X p) (y : K.X q) :
    (J.symmetricPairingCoeff K m (s + 1)).hom (((J.symmetricPairingComplex K).d n m).hom φ)
        p q ⟨h⟩ x y =
      q.negOnePow • (J.symmetricPairingCoeff K n (s + 1)).hom φ p q' ⟨hq'⟩ x ((K.d q q').hom y) +
        (p + q).negOnePow •
          (J.symmetricPairingCoeff K n (s + 1)).hom φ p' q ⟨hp'⟩ ((K.d p p').hom x) y +
        (n + s).negOnePow •
          ((J.symmetricPairingCoeff K n s).hom φ p q ⟨by push_cast at h; omega⟩ x y +
            (-1 : ℤ) ^ (s + 1) • (p * q).negOnePow •
              J ((J.symmetricPairingCoeff K n s).hom φ q p ⟨by push_cast at h; omega⟩ y x)) := by
  obtain rfl : q' = -p - (n + (s + 1 : ℕ)) := by omega
  obtain rfl : p' = -q - (n + (s + 1 : ℕ)) := by omega
  rw [← AddCommGrpCat.comp_apply, ChainComplex.homotopyFixedPoints_d_coeff_succ _ _ _ hnm]
  simp [Units.smul_def]

/-- The chain map `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` induced by pulling back pairings
along a chain map `φ : K' ⟶ K`. -/
def symmetricPairingComplexMap (φ : K' ⟶ K) :
    J.symmetricPairingComplex K ⟶ J.symmetricPairingComplex K' :=
  ChainComplex.homotopyFixedPointsMap _ _ (J.pairingComplexMap φ φ)
    (J.pairingComplexMap_comp_pairingTranspose φ φ).symm

/-- The pullback of elements of `Hom_R(K, DK)^{hC₂}` is the map of homotopy fixed points induced by
the pullback of pairings. -/
theorem symmetricPairingComplexMap_def (φ : K' ⟶ K) :
    J.symmetricPairingComplexMap φ = ChainComplex.homotopyFixedPointsMap
      (J.pairingTranspose_comp_pairingTranspose K K)
      (J.pairingTranspose_comp_pairingTranspose K' K') (J.pairingComplexMap φ φ)
      (J.pairingComplexMap_comp_pairingTranspose φ φ).symm :=
  (rfl)

variable (K) in
/-- Pulling back elements of `Hom_R(K, DK)^{hC₂}` along the identity is the identity. -/
@[simp]
theorem symmetricPairingComplexMap_id : J.symmetricPairingComplexMap (𝟙 K) = 𝟙 _ := by
  simp only [symmetricPairingComplexMap, pairingComplexMap_id]
  exact ChainComplex.homotopyFixedPointsMap_id _

variable (K' K) in
/-- Pulling back elements of `Hom_R(K, DK)^{hC₂}` along the zero map is zero. -/
@[simp]
theorem symmetricPairingComplexMap_zero : J.symmetricPairingComplexMap (0 : K' ⟶ K) = 0 := by
  simp only [symmetricPairingComplexMap, pairingComplexMap_zero_left]
  exact ChainComplex.homotopyFixedPointsMap_zero _

/-- Pulling back elements of `Hom_R(K, DK)^{hC₂}` along a composite is the composite of the
pullbacks, in the opposite order. -/
@[reassoc]
theorem symmetricPairingComplexMap_comp (φ : K'' ⟶ K') (φ' : K' ⟶ K) :
    J.symmetricPairingComplexMap (φ ≫ φ') =
      J.symmetricPairingComplexMap φ' ≫ J.symmetricPairingComplexMap φ := by
  simp only [symmetricPairingComplexMap, pairingComplexMap_comp]
  exact ChainComplex.homotopyFixedPointsMap_comp _ _ _ _

/-- Pulling back a symmetric class along `φ'` and then along `φ` is pulling it back along the
composite `φ ≫ φ'`. -/
theorem homologyMap_symmetricPairingComplexMap_comp_apply (φ : K'' ⟶ K') (φ' : K' ⟶ K) {n : ℤ}
    (q : (J.symmetricPairingComplex K).homology n) :
    (homologyMap (J.symmetricPairingComplexMap φ) n).hom
        ((homologyMap (J.symmetricPairingComplexMap φ') n).hom q) =
      (homologyMap (J.symmetricPairingComplexMap (φ ≫ φ')) n).hom q := by
  rw [symmetricPairingComplexMap_comp, homologyMap_comp, AddCommGrpCat.comp_apply]

/-- The pullback of an element of `Hom_R(K, DK)^{hC₂}` has as underlying pairing the pullback of
the underlying pairing. -/
@[reassoc (attr := simp)]
theorem symmetricPairingComplexMap_comp_homotopyFixedPointsπ (φ : K' ⟶ K) :
    J.symmetricPairingComplexMap φ ≫
        (J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
          (J.pairingTranspose_comp_pairingTranspose K' K') =
      (J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K) ≫ J.pairingComplexMap φ φ :=
  ChainComplex.homotopyFixedPointsMap_comp_homotopyFixedPointsπ _ _

/-- The pairing underlying the pullback of an element `φ` of `Hom_R(K, DK)^{hC₂}` along `f` is
`(x, y) ↦ φ₀ (f x, f y)`. -/
-- Not a `simp` lemma: `simp` rewrites the projection to the coefficient `φ₀` by
-- `homotopyFixedPointsπ_f`, and then uses `symmetricPairingComplexMap_f_coeff_apply`.
theorem homotopyFixedPointsπ_f_symmetricPairingComplexMap_f_apply (f : K' ⟶ K) {n : ℤ}
    (φ : (J.symmetricPairingComplex K).X n) (p q : ℤ) (h : p + q + n = 0) (x : K'.X p)
    (y : K'.X q) :
    (((J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
        (J.pairingTranspose_comp_pairingTranspose K' K')).f n).hom
          (((J.symmetricPairingComplexMap f).f n).hom φ) p q ⟨h⟩ x y =
      (((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
        (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom φ p q ⟨h⟩
          ((f.f p).hom x) ((f.f q).hom y) := by
  rw [← AddCommGrpCat.comp_apply, ← comp_f, symmetricPairingComplexMap_comp_homotopyFixedPointsπ,
    comp_f, AddCommGrpCat.comp_apply, pairingComplexMap_f_apply]

variable (K) in
/-- The homology class of pairings **underlying a symmetric class** `q ∈ H_n(Hom_R(K, DK)^{hC₂})`:
the map induced on homology by the projection of the homotopy fixed points. -/
def symmetricPairingHomologyForget (n : ℤ) :
    (J.symmetricPairingComplex K).homology n →+ (J.pairingComplex K K).homology n :=
  (homologyMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
    (J.pairingTranspose_comp_pairingTranspose K K)) n).hom

variable (K) in
/-- The map to underlying classes is the map induced on homology by the projection
`Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K, DK)`. -/
theorem symmetricPairingHomologyForget_def (n : ℤ) : J.symmetricPairingHomologyForget K n =
    (homologyMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
      (J.pairingTranspose_comp_pairingTranspose K K)) n).hom :=
  (rfl)

/-- The underlying class of the pullback of a symmetric class is the pullback of its underlying
class. -/
@[simp]
theorem symmetricPairingHomologyForget_homologyMap (φ : K' ⟶ K) {n : ℤ}
    (q : (J.symmetricPairingComplex K).homology n) :
    J.symmetricPairingHomologyForget K' n ((homologyMap (J.symmetricPairingComplexMap φ) n).hom q) =
      (homologyMap (J.pairingComplexMap φ φ) n).hom (J.symmetricPairingHomologyForget K n q) := by
  have h := congr((homologyMap $(J.symmetricPairingComplexMap_comp_homotopyFixedPointsπ φ) n).hom q)
  simpa only [symmetricPairingHomologyForget_def, homologyMap_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply] using h

/-- Transport of symmetric structures along a composite is the composite of the transports. -/
theorem homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply
    {C C' C'' : ChainComplex (ModuleCat.{v} R) ℤ}
    (φ : C ⟶ C') (ψ : C' ⟶ C'') {n : ℤ}
    (q : (J.symmetricPairingComplex (J.formDualComplex C)).homology n) :
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap (φ ≫ ψ))) n).hom q =
      (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap ψ)) n).hom
        ((homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom q) := by
  rw [formDualComplexMap_comp, symmetricPairingComplexMap_comp, homologyMap_comp,
    AddCommGrpCat.comp_apply]

/-- The class underlying the class of a cycle `φ = (φ₀, φ₁, …)` is the class of `φ₀`. -/
@[simp]
theorem symmetricPairingHomologyForget_homologyπ {n : ℤ}
    (z : (J.symmetricPairingComplex K).cycles n) :
    J.symmetricPairingHomologyForget K n (((J.symmetricPairingComplex K).homologyπ n).hom z) =
      ((J.pairingComplex K K).homologyπ n).hom
        ((cyclesMap ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K)) n).hom z) := by
  rw [symmetricPairingHomologyForget_def, addCommGrpCat_homologyMap_homologyπ_apply]

/-- The class of pairings underlying a symmetric class is invariant under transposition. -/
@[simp]
theorem homologyMap_pairingTranspose_symmetricPairingHomologyForget {n : ℤ}
    (q : (J.symmetricPairingComplex K).homology n) :
    (homologyMap (J.pairingTranspose K K) n).hom (J.symmetricPairingHomologyForget K n q) =
      J.symmetricPairingHomologyForget K n q := by
  have h := congr($((ChainComplex.homotopyFixedPointsπHomotopy _ _
    (J.pairingTranspose_comp_pairingTranspose K K)).homologyMap_eq n).hom q)
  simpa only [symmetricPairingHomologyForget_def, homologyMap_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply] using h

/-- The coefficients of the pullback of an element of `Hom_R(K, DK)^{hC₂}` are the pullbacks of its
coefficients. -/
@[reassoc (attr := simp)]
theorem symmetricPairingComplexMap_f_coeff (φ : K' ⟶ K) (n : ℤ) (s : ℕ) :
    (J.symmetricPairingComplexMap φ).f n ≫
        (J.pairingComplex K' K').homotopyFixedPointsCoeff (J.pairingTranspose K' K')
          (J.pairingTranspose_comp_pairingTranspose K' K') n s =
      (J.pairingComplex K K).homotopyFixedPointsCoeff (J.pairingTranspose K K)
          (J.pairingTranspose_comp_pairingTranspose K K) n s ≫
        (J.pairingComplexMap φ φ).f (n + s) :=
  ChainComplex.homotopyFixedPointsMap_f_coeff _ _ n s

/-- The coefficients of the pullback of an element `φ` of `Hom_R(K, DK)^{hC₂}` along `f` are
`(x, y) ↦ φ_s (f x, f y)`. -/
@[simp]
theorem symmetricPairingComplexMap_f_coeff_apply (f : K' ⟶ K) {n : ℤ} (s : ℕ)
    (φ : (J.symmetricPairingComplex K).X n) (p q : ℤ) (h : p + q + (n + s) = 0) (x : K'.X p)
    (y : K'.X q) :
    (J.symmetricPairingCoeff K' n s).hom (((J.symmetricPairingComplexMap f).f n).hom φ)
        p q ⟨h⟩ x y =
      (J.symmetricPairingCoeff K n s).hom φ p q ⟨h⟩ ((f.f p).hom x) ((f.f q).hom y) := by
  rw [← AddCommGrpCat.comp_apply, symmetricPairingComplexMap_f_coeff, AddCommGrpCat.comp_apply,
    pairingComplexMap_f_apply]

variable {J} in
/-- The pullbacks of elements of `Hom_R(K, DK)^{hC₂}` of degree `n` along two chain maps agree if
the pullbacks of pairings of all degrees `m ≥ n` do. -/
theorem symmetricPairingComplexMap_f_eq_of_le {φ ψ : K' ⟶ K} {n : ℤ}
    (h : ∀ m, n ≤ m → (J.pairingComplexMap φ φ).f m = (J.pairingComplexMap ψ ψ).f m) :
    (J.symmetricPairingComplexMap φ).f n = (J.symmetricPairingComplexMap ψ).f n := by
  refine ChainComplex.homotopyFixedPoints_hom_ext fun s ↦ ?_
  rw [symmetricPairingComplexMap_f_coeff, symmetricPairingComplexMap_f_coeff, h _ (by lia)]

end TauCeti.ModuleWithInvolution

namespace Homotopy

open TauCeti TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K K' : ChainComplex (ModuleCat.{v} R) ℤ} {φ₁ φ₂ : K' ⟶ K}

/-- The map `f ↦ ((x, y) ↦ (-1)^(p + 1) f (h x, h y))` raising the degree of pairings by `2`. -/
private def pairingSquareHom (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) {i j : ℤ}
    (hij : i + 2 = j) : J.Pairings K K i →+ J.Pairings K' K' j where
  toFun f p q hpq := (p + 1).negOnePow •
    (J.formDualMap (h.hom q (q + 1)).hom ∘ₗ f (p + 1) (q + 1) ⟨by have := hpq.down; omega⟩ ∘ₗ
      (h.hom p (p + 1)).hom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [smul_add]

private lemma pairingSquareHom_apply (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) {i j : ℤ}
    (hij : i + 2 = j) (f : J.Pairings K K i) (p q : ℤ) (hpq : p + q + j = 0) (x : K'.X p)
    (y : K'.X q) : h.pairingSquareHom J hij f p q ⟨hpq⟩ x y =
      (p + 1).negOnePow • f (p + 1) (q + 1) ⟨by omega⟩ ((h.hom p (p + 1)).hom x)
        ((h.hom q (q + 1)).hom y) := by
  simp [pairingSquareHom, Units.smul_def]

/-- The anti-invariant family `f ↦ ((x, y) ↦ (-1)^(p + 1) f (h x, h y))` of degree `2` between the
complexes of pairings, for a homotopy `h`; it is zero between degrees which do not differ by `2`.
Its boundary measures the failure of the homotopy `h.pairingComplexMap h J` to commute with
transposition (`Homotopy.pairingTranspose_comp_pairingComplexMap_hom_comp_pairingTranspose_sub`). -/
def pairingSquare (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) (i j : ℤ) :
    (J.pairingComplex K K).X i ⟶ (J.pairingComplex K' K').X j :=
  if hij : i + 2 = j then AddCommGrpCat.ofHom (h.pairingSquareHom J hij) else 0

/-- The values of `pairingSquare`. -/
lemma pairingSquare_apply (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) {i j : ℤ}
    (hij : i + 2 = j) (f : (J.pairingComplex K K).X i) (p q : ℤ) (hpq : p + q + j = 0)
    (x : K'.X p) (y : K'.X q) :
    (h.pairingSquare J i j).hom f p q ⟨hpq⟩ x y =
      (p + 1).negOnePow • f (p + 1) (q + 1) ⟨by omega⟩ ((h.hom p (p + 1)).hom x)
        ((h.hom q (q + 1)).hom y) := by
  rw [show h.pairingSquare J i j = AddCommGrpCat.ofHom (h.pairingSquareHom J hij) from
    dite_eq_left hij]
  exact h.pairingSquareHom_apply J hij f p q hpq x y

/-- `pairingSquare` vanishes between degrees which do not differ by `2`. -/
lemma pairingSquare_eq_zero (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) {i j : ℤ}
    (hij : i + 2 ≠ j) : h.pairingSquare J i j = 0 :=
  dite_eq_right hij

/-- The family `pairingSquare` is anti-invariant under transposition. -/
lemma pairingTranspose_comp_pairingSquare_comp_pairingTranspose (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) (i j : ℤ) :
    (J.pairingTranspose K K).f i ≫ h.pairingSquare J i j ≫ (J.pairingTranspose K' K').f j =
      -h.pairingSquare J i j := by
  by_cases hij : i + 2 = j
  swap
  · simp [h.pairingSquare_eq_zero J hij]
  ext f p q hpq x y
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_neg,
    _root_.neg_apply, pairingComplex_X_neg_apply, LinearMap.neg_apply,
    pairingTranspose_f_apply, pairingSquare_apply h J hij, map_zsmul_unit, apply_apply, smul_smul,
    ← Int.negOnePow_add]
  rw [← Units.neg_smul, ← Int.negOnePow_succ]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨p * q + q, by ring⟩

/-- The two homotopies between the pullbacks along `φ₁` and `φ₂` given by `h` and by the
transposes differ by the boundary of `pairingSquare`. -/
lemma pairingTranspose_comp_pairingComplexMap_hom_comp_pairingTranspose_sub (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) {i j k l : ℤ} (hki : k + 1 = i) (hjl : j + 1 = l) :
    (J.pairingTranspose K K).f i ≫ (h.pairingComplexMap h J).hom i j ≫
        (J.pairingTranspose K' K').f j - (h.pairingComplexMap h J).hom i j =
      h.pairingSquare J i l ≫ (J.pairingComplex K' K').d l j -
        (J.pairingComplex K K).d i k ≫ h.pairingSquare J k j := by
  by_cases hij : i + 1 = j
  swap
  · rw [Homotopy.zero _ i j (by simpa using hij), h.pairingSquare_eq_zero J (by omega),
      h.pairingSquare_eq_zero J (by omega)]
    simp
  ext f p q hpq x y
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_sub,
    _root_.sub_apply, pairingComplex_X_sub_apply, LinearMap.sub_apply,
    pairingTranspose_f_apply, pairingComplexMap_hom_apply h h J hij, pairingComplex_d_apply,
    pairingSquare_apply h J (show i + 2 = l by omega),
    pairingSquare_apply h J (show k + 2 = j by omega), map_add, map_zsmul_unit, apply_apply,
    smul_smul, smul_add, ← Int.negOnePow_add]
  rw [pairing_congr_right f (fun b z ↦ (h.hom (-p - l) b).hom ((K'.d q (-p - l)).hom z))
      (show -p - l + 1 = q by omega) _ (by omega),
    pairing_congr_left f (fun a z ↦ (h.hom (-q - l) a).hom ((K'.d p (-q - l)).hom z))
      (show -q - l + 1 = p by omega) _ (by omega),
    pairing_congr_right f (fun b z ↦ (K.d (q + 1) b).hom ((h.hom q (q + 1)).hom z))
      (show -(p + 1) - i = q by omega) _ (by omega),
    pairing_congr_left f (fun a z ↦ (K.d (p + 1) a).hom ((h.hom p (p + 1)).hom z))
      (show -(q + 1) - i = p by omega) _ (by omega),
    h.comm_apply_of_rel (down_mk q (-p - l) (by omega)) (down_mk (q + 1) q rfl) y,
    h.comm_apply_of_rel (down_mk p (-q - l) (by omega)) (down_mk (p + 1) p rfl) x]
  -- All signs are `(-1)^i` or `(-1)^(i + p)`, up to a global sign.
  have s₁ : (p * q + (i + q + q * (p + 1))).negOnePow = i.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨p * q + q, by ring⟩
  have s₂ : (p * q + (i + (q + 1) * p)).negOnePow = (i + p).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩
  have s₃ : (q + (p + 1)).negOnePow = i.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨-i, by omega⟩
  have s₄ : (p + q + (-q - l + 1)).negOnePow = -(i + p).negOnePow := by
    rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]; exact ⟨-i - 1, by omega⟩
  have s₅ : (p + 1 + (q + 1)).negOnePow = -i.negOnePow := by
    rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]; exact ⟨-i, by omega⟩
  have s₆ : (p + 1 + (p + 1 + (q + 1))).negOnePow = (i + p).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨1 - i, by omega⟩
  simp only [s₁, s₂, s₃, s₄, s₅, s₆, map_add, add_apply, smul_add,
    Units.neg_smul]
  abel

/-- **Homotopic chain maps induce homotopic maps on symmetric structures.** A homotopy from `φ₁` to
`φ₂` gives a homotopy between the pullbacks `Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}` along `φ₁`
and `φ₂`, although the homotopy between the pullbacks of pairings does not commute with
transposition. -/
def symmetricPairingComplexMap (h : Homotopy φ₁ φ₂) (J : ModuleWithInvolution R M) :
    Homotopy (J.symmetricPairingComplexMap φ₁) (J.symmetricPairingComplexMap φ₂) :=
  (h.pairingComplexMap h J).homotopyFixedPointsMap _ _ (h.pairingSquare J)
    (fun _ _ _ _ hki _ ↦
      h.pairingTranspose_comp_pairingComplexMap_hom_comp_pairingTranspose_sub J hki)
    fun i j _ ↦ h.pairingTranspose_comp_pairingSquare_comp_pairingTranspose J i j

/-- **The homotopy between pullbacks of symmetric structures, in position `0`.** From degree `n` to
degree `m = n + 1`, for `x` of degree `p`, it is
`(-1)^(n + p) φ₀(φ₁ x, h y) + (-1)^n φ₀(h x, φ₂ y)`. -/
theorem symmetricPairingComplexMap_hom_coeff_zero_apply (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) {n m : ℤ} (hnm : n + 1 = m)
    (φ : (J.symmetricPairingComplex K).X n) {p q : ℤ} (hpq : p + q + (m + (0 : ℕ)) = 0)
    (x : K'.X p) (y : K'.X q) :
    (J.symmetricPairingCoeff K' m 0).hom
        (((h.symmetricPairingComplexMap J).hom n m).hom φ) p q ⟨hpq⟩ x y =
      (n + p).negOnePow • (J.symmetricPairingCoeff K n 0).hom φ p (q + 1) ⟨by omega⟩
          ((φ₁.f p).hom x) ((h.hom q (q + 1)).hom y) +
        n.negOnePow • (J.symmetricPairingCoeff K n 0).hom φ (p + 1) q ⟨by omega⟩
          ((h.hom p (p + 1)).hom x) ((φ₂.f q).hom y) := by
  rw [← AddCommGrpCat.comp_apply, symmetricPairingComplexMap,
    homotopyFixedPointsMap_hom_coeff_zero, AddCommGrpCat.comp_apply,
    pairingComplexMap_hom_apply h h J (by push_cast; omega)]
  simp

/-- **The homotopy between pullbacks of symmetric structures, in position `s + 1`.** From degree `n`
to degree `m = n + 1`, for `x` of degree `p` and `y` of degree `q`, it is
`(-1)^(n + s + 1 + p) φ_{s + 1}(φ₁ x, h y) + (-1)^(n + s + 1) φ_{s + 1}(h x, φ₂ y) +
(-1)^(n + p + (p + 1) (q + 1)) J (φ_s(h y, h x))`. -/
theorem symmetricPairingComplexMap_hom_coeff_succ_apply (h : Homotopy φ₁ φ₂)
    (J : ModuleWithInvolution R M) {n m : ℤ} (hnm : n + 1 = m) (s : ℕ)
    (φ : (J.symmetricPairingComplex K).X n) {p q : ℤ} (hpq : p + q + (m + (s + 1 : ℕ)) = 0)
    (x : K'.X p) (y : K'.X q) :
    (J.symmetricPairingCoeff K' m (s + 1)).hom
        (((h.symmetricPairingComplexMap J).hom n m).hom φ) p q ⟨hpq⟩ x y =
      (n + (s + 1 : ℕ) + p).negOnePow •
          (J.symmetricPairingCoeff K n (s + 1)).hom φ p (q + 1) ⟨by omega⟩
            ((φ₁.f p).hom x) ((h.hom q (q + 1)).hom y) +
        (n + (s + 1 : ℕ)).negOnePow •
          (J.symmetricPairingCoeff K n (s + 1)).hom φ (p + 1) q ⟨by omega⟩
            ((h.hom p (p + 1)).hom x) ((φ₂.f q).hom y) +
        (n + p + (p + 1) * (q + 1)).negOnePow •
          J ((J.symmetricPairingCoeff K n s).hom φ (q + 1) (p + 1) ⟨by push_cast at hpq; omega⟩
            ((h.hom q (q + 1)).hom y) ((h.hom p (p + 1)).hom x)) := by
  rw [← AddCommGrpCat.comp_apply, symmetricPairingComplexMap,
    homotopyFixedPointsMap_hom_coeff_succ _ _ _ _ _ _ hnm]
  simp only [AddCommGrpCat.hom_add, _root_.add_apply]
  simp only [Units.smul_def, AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, pairingComplex_X_add_apply, pairingComplex_X_zsmul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, _root_.add_apply, _root_.smul_apply]
  simp only [← Units.smul_def]
  rw [pairingComplexMap_hom_apply h h J (by omega), pairingSquare_apply h J (by push_cast; omega),
    pairingTranspose_f_apply, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff, ← hnm]
  exact ⟨1, by ring⟩

/-- **Naturality of the homotopy between maps of symmetric structures.** Let `h` be a homotopy
between `φ₁` and `φ₂` and `k` one between `ψ₁` and `ψ₂`, and let `a` and `b` be chain maps which
commute with `φ₁` and `ψ₁` and with the homotopies, hence also with `φ₂` and `ψ₂`. Then the
homotopies induced on `Hom_R(K, DK)^{hC₂}` commute with the pullbacks along `a` and `b`. -/
@[reassoc]
theorem symmetricPairingComplexMap_hom_comp_f {L L' : ChainComplex (ModuleCat.{v} R) ℤ}
    {ψ₁ ψ₂ : L' ⟶ L} (h : Homotopy φ₁ φ₂) (k : Homotopy ψ₁ ψ₂)
    (J : ModuleWithInvolution R M) {a : L' ⟶ K'} {b : L ⟶ K} (h₁ : ψ₁ ≫ b = a ≫ φ₁)
    (hk : ∀ p, k.hom p (p + 1) ≫ b.f (p + 1) = a.f p ≫ h.hom p (p + 1)) (n m : ℤ) :
    (h.symmetricPairingComplexMap J).hom n m ≫ (J.symmetricPairingComplexMap a).f m =
      (J.symmetricPairingComplexMap b).f n ≫ (k.symmetricPairingComplexMap J).hom n m := by
  by_cases hnm : n + 1 = m
  swap
  · rw [Homotopy.zero _ n m (by simpa using hnm), Homotopy.zero _ n m (by simpa using hnm),
      zero_comp, comp_zero]
  have h₂ : ψ₂ ≫ b = a ≫ φ₂ := by
    ext p : 1
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by ring⟩
    have hd (j : ℤ) : (down ℤ).Rel (j + 1) j := rfl
    have h₁' := congr(($h₁).f (r + 1))
    rw [comp_f, comp_f, k.comm, h.comm, dNext_eq _ (hd r), dNext_eq _ (hd r),
      prevD_eq _ (hd (r + 1)), prevD_eq _ (hd (r + 1))] at h₁'
    simpa only [comp_f, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hk, ← b.comm,
      a.comm_assoc, reassoc_of% hk, add_right_inj] using h₁'
  have e₁ (p : ℤ) (x : L'.X p) : (b.f p).hom ((ψ₁.f p).hom x) = (φ₁.f p).hom ((a.f p).hom x) :=
    congr(($h₁).f p x)
  have e₂ (p : ℤ) (x : L'.X p) : (b.f p).hom ((ψ₂.f p).hom x) = (φ₂.f p).hom ((a.f p).hom x) :=
    congr(($h₂).f p x)
  have e₃ (p : ℤ) (x : L'.X p) : (b.f (p + 1)).hom ((k.hom p (p + 1)).hom x) =
      (h.hom p (p + 1)).hom ((a.f p).hom x) := congr($(hk p) x)
  refine ChainComplex.homotopyFixedPoints_hom_ext fun s ↦ ?_
  rw [Category.assoc, symmetricPairingComplexMap_f_coeff]
  ext φ p q hpq x y
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  rw [pairingComplexMap_f_apply]
  rcases s with _ | s
  · rw [h.symmetricPairingComplexMap_hom_coeff_zero_apply J hnm,
      k.symmetricPairingComplexMap_hom_coeff_zero_apply J hnm]
    simp only [symmetricPairingComplexMap_f_coeff_apply, e₁, e₂, e₃]
  · rw [h.symmetricPairingComplexMap_hom_coeff_succ_apply J hnm,
      k.symmetricPairingComplexMap_hom_coeff_succ_apply J hnm]
    simp only [symmetricPairingComplexMap_f_coeff_apply, e₁, e₂, e₃]

end Homotopy

namespace HomotopyEquiv

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **Homotopy invariance of the homotopy fixed points of the transposition.** A homotopy
equivalence `K' ≃ K` induces a homotopy equivalence `Hom_R(K, DK)^{hC₂} ≃ Hom_R(K', DK')^{hC₂}`. -/
def symmetricPairingComplex (e : HomotopyEquiv K' K) (J : TauCeti.ModuleWithInvolution R M) :
    HomotopyEquiv (J.symmetricPairingComplex K) (J.symmetricPairingComplex K') where
  hom := J.symmetricPairingComplexMap e.hom
  inv := J.symmetricPairingComplexMap e.inv
  homotopyHomInvId := (Homotopy.ofEq (symmetricPairingComplexMap_comp J _ _).symm).trans <|
    (e.homotopyInvHomId.symmetricPairingComplexMap J).trans
      (.ofEq (symmetricPairingComplexMap_id J K))
  homotopyInvHomId := (Homotopy.ofEq (symmetricPairingComplexMap_comp J _ _).symm).trans <|
    (e.homotopyHomInvId.symmetricPairingComplexMap J).trans
      (.ofEq (symmetricPairingComplexMap_id J K'))

/-- The homotopy equivalence of homotopy fixed points is the pullback along the forward map. -/
@[simp]
theorem symmetricPairingComplex_hom (e : HomotopyEquiv K' K)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e.symmetricPairingComplex J).hom = J.symmetricPairingComplexMap e.hom :=
  (rfl)

/-- Its inverse is the pullback along the inverse map. -/
@[simp]
theorem symmetricPairingComplex_inv (e : HomotopyEquiv K' K)
    (J : TauCeti.ModuleWithInvolution R M) :
    (e.symmetricPairingComplex J).inv = J.symmetricPairingComplexMap e.inv :=
  (rfl)

end HomotopyEquiv

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- A homotopy equivalence `K' ≃ K` induces a quasi-isomorphism
`Hom_R(K, DK)^{hC₂} ⟶ Hom_R(K', DK')^{hC₂}`. -/
theorem quasiIso_symmetricPairingComplexMap (e : HomotopyEquiv K' K) :
    QuasiIso (J.symmetricPairingComplexMap e.hom) :=
  (e.symmetricPairingComplex J).quasiIso_hom

/-- **The homology of `Hom_R(DC, DDC)^{hC₂}` depends only on the homotopy type of `C`.**
A homotopy equivalence `C' ≃ C` induces a quasi-isomorphism
`Hom_R(DC', DDC')^{hC₂} ⟶ Hom_R(DC, DDC)^{hC₂}`, by pulling back pairings along the dual map
`DC ⟶ DC'`. When the bidual maps are isomorphisms, these are the groups of Ranicki's symmetric
structure classes. -/
theorem quasiIso_symmetricPairingComplexMap_formDualComplexMap
    {C C' : ChainComplex (ModuleCat.{v} R) ℤ} (e : HomotopyEquiv C' C) :
    QuasiIso (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) := by
  simpa using J.quasiIso_symmetricPairingComplexMap (e.formDualComplex J)

end TauCeti.ModuleWithInvolution
