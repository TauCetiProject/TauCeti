/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration

/-!
# The enveloping algebra of an abelian Lie algebra is its symmetric algebra

Let `L` be an abelian Lie algebra over a commutative ring `R`, that is, one whose bracket vanishes
identically (`IsLieAbelian L`). This file proves that the canonical map
`ι : L → UniversalEnvelopingAlgebra R L` exhibits `U(L)` as the **symmetric algebra** of the
`R`-module `L`, and reads off the resulting basis of `U(L)`.

## What this says

The defining relation of `U(L)` is `ι x * ι y - ι y * ι x = ι ⁅x, y⁆`, so for an abelian `L` it is
the commutativity relation and nothing else: `U(L)` is commutative
(`TauCeti.UniversalEnvelopingAlgebra.instCommRing`), and it is the *universal* commutative
`R`-algebra containing `L`, which is the symmetric algebra. Both algebras are therefore built by
the same universal property, and the comparison is the pair of lifts in either direction; nothing
finer, and in particular no Poincaré--Birkhoff--Witt input, is used.

The consequence that is not visible in the universal property is the **basis**. The symmetric
algebra of a free module is a polynomial algebra (Mathlib's
`SymmetricAlgebra.equivMvPolynomial`), so for a basis `b` of `L` the algebra `U(L)` is the
polynomial algebra on the `b i` (`TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv`) and the
monomials `∏ᵢ ι(b i) ^ nᵢ` are an `R`-basis of it
(`TauCeti.UniversalEnvelopingAlgebra.basisMonomials`). That is the Poincaré--Birkhoff--Witt
ordered-monomial theorem for an abelian Lie algebra: the ordering of a monomial carries no
information here, since the generators commute, so a monomial is recorded by its exponent
function `n : κ →₀ ℕ` rather than by a sorted word.

The comparison also makes `ι` injective on any abelian `L`
(`TauCeti.UniversalEnvelopingAlgebra.ι_injective_of_isLieAbelian`), with no hypothesis on `L`
as a module: it identifies `ι` with the canonical map `L → S(L)`, which the square-zero
extension `R ⊕ L` retracts.
For a general Lie algebra injectivity is instead a corollary of Poincaré--Birkhoff--Witt, which
over a commutative ring needs `L` to be free (or at least projective) as an `R`-module, and is
unconditional only over a field.

## Where it is used

A Cartan subalgebra `H` of a Lie algebra `L` with non-degenerate Killing form is abelian, by
Mathlib's `LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra`; that instance also asks that
`L` be free and finite as an `R`-module, that `R` be an integral domain and a principal ideal ring,
and that `L` be Artinian, all of which hold for a finite-dimensional Lie algebra over a field.
`TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv` then applies to `H` with no hypotheses
of its own beyond that abelianness, and identifies `U(H)` with `S(H)`. This identification is used
in the Harish-Chandra projection from the center of `U(L)` to `S(H)`.

## Main definitions and results

* `TauCeti.UniversalEnvelopingAlgebra.instCommRing`: the enveloping algebra of an abelian Lie
  algebra is commutative.
* `TauCeti.UniversalEnvelopingAlgebra.ι_mem_center`: the canonical generators of the enveloping
  algebra of an abelian Lie algebra are central.
* `TauCeti.UniversalEnvelopingAlgebra.isSymmetricAlgebra_ι` and
  `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv`: **`ι : L → U(L)` exhibits `U(L)` as
  the symmetric algebra of `L`**, with the resulting algebra isomorphism `S(L) ≃ₐ[R] U(L)`.
* `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltration_iff` and
  `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff`:
  the comparison matches the PBW filtration of `U(L)` with the degree filtration of `S(L)`;
  `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_mem_pbwFiltration_iff` and
  `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_mem_pbwFiltrationPrevious_iff` state
  the same in the forward direction.
* `TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv`: for a basis of `L`, the identification of
  `U(L)` with a polynomial algebra.
* `TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_mem_pbwFiltration` and
  `TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_mem_pbwFiltrationPrevious_iff`: a nonzero
  homogeneous polynomial of degree `k` has PBW filtration degree exactly `k`.
* `TauCeti.UniversalEnvelopingAlgebra.ι_injective_of_isLieAbelian`: `ι` is injective, with no
  hypothesis on `L` as an `R`-module.
* `TauCeti.UniversalEnvelopingAlgebra.basisMonomials`: the monomial basis of `U(L)`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Chapter V, §17
  (the Poincaré--Birkhoff--Witt theorem; §17.2 is the abelian case).
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

universe u v w

namespace TauCeti.UniversalEnvelopingAlgebra

open Module

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] [IsLieAbelian L]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-! ### Commutativity -/

/-- **The enveloping algebra of an abelian Lie algebra is commutative.** The defining relation
`ι x * ι y - ι y * ι x = ι ⁅x, y⁆` of `U(L)` reads `ι x * ι y = ι y * ι x` when the bracket
vanishes, and `U(L)` is generated by the scalars and those generators. -/
instance instCommRing : CommRing U :=
  { (inferInstance : Ring U) with
    mul_comm := fun a b ↦ by
      -- the canonical generators commute, their commutator being the image of the bracket
      have hgen : (Set.range ⇑(_root_.UniversalEnvelopingAlgebra.ι R (L := L))).Pairwise
          Commute := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
        exact commute_of_lie_eq_zero (AlgHom.id R U) (trivial_lie_zero L L x y)
      -- and those generators generate `U(L)` as an `R`-algebra
      have hcomm := _root_.Algebra.isMulCommutative_adjoin R hgen
      rw [adjoin_range_ι R L] at hcomm
      exact setLike_mul_comm (s := (⊤ : Subalgebra R U)) _root_.Algebra.mem_top
        _root_.Algebra.mem_top }

/-- In `U(L)` for an abelian Lie algebra `L`, the canonical generators are central. -/
theorem ι_mem_center (y : L) :
    _root_.UniversalEnvelopingAlgebra.ι R y ∈ Subalgebra.center R U :=
  ι_mem_center_of_mem_center <|
    (LieModule.mem_maxTrivSubmodule R L L y).mpr fun x => trivial_lie_zero L L x y

/-! ### The comparison with the symmetric algebra -/

/-- The canonical map `L → S(L)` into the symmetric algebra, as a homomorphism of Lie algebras:
the bracket on `L` vanishes and the bracket on `S(L)` is the commutator of a commutative ring. -/
private def toSymmetricAlgebra : L →ₗ⁅R⁆ SymmetricAlgebra R L :=
  { SymmetricAlgebra.ι R L with
    map_lie' := fun {x y} => by
      simp [trivial_lie_zero L L x y, LieRing.of_associative_ring_bracket, mul_comm] }

private theorem toSymmetricAlgebra_apply (x : L) :
    toSymmetricAlgebra R L x = SymmetricAlgebra.ι R L x :=
  rfl

/-- The comparison `S(L) → U(L)`, the lift of `ι` through the universal property of the symmetric
algebra. It is the underlying algebra homomorphism of
`TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv`. -/
private def liftι : SymmetricAlgebra R L →ₐ[R] U :=
  SymmetricAlgebra.lift ((_root_.UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U) : L →ₗ[R] U)

private theorem liftι_ι (x : L) :
    liftι R L (SymmetricAlgebra.ι R L x) = _root_.UniversalEnvelopingAlgebra.ι R x :=
  SymmetricAlgebra.lift_ι_apply _ x

/-- The comparison `U(L) → S(L)`, the lift of `toSymmetricAlgebra` through the universal property
of the enveloping algebra. -/
private def liftSym : U →ₐ[R] SymmetricAlgebra R L :=
  _root_.UniversalEnvelopingAlgebra.lift R (toSymmetricAlgebra R L)

private theorem liftSym_ι (x : L) :
    liftSym R L (_root_.UniversalEnvelopingAlgebra.ι R x) = SymmetricAlgebra.ι R L x :=
  (_root_.UniversalEnvelopingAlgebra.lift_ι_apply R _ x).trans (toSymmetricAlgebra_apply R L x)

-- `ext` is `SymmetricAlgebra.algHom_ext`: the two sides agree once they agree on the canonical
-- generators of `S(L)`.
private theorem liftSym_comp_liftι :
    (liftSym R L).comp (liftι R L) = AlgHom.id R (SymmetricAlgebra R L) := by
  ext x
  simp only [LinearMap.coe_comp, LinearMap.coe_ofClass, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.coe_id, id_eq, liftι_ι, liftSym_ι]

private theorem liftSym_liftι (s : SymmetricAlgebra R L) : liftSym R L (liftι R L s) = s :=
  AlgHom.congr_fun (liftSym_comp_liftι R L) s

-- `ext` is `UniversalEnvelopingAlgebra.hom_ext`: the two sides agree once they agree on the
-- canonical generators of `U(L)`.
private theorem liftι_comp_liftSym : (liftι R L).comp (liftSym R L) = AlgHom.id R U := by
  ext x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply, AlgHom.id_apply,
    liftSym_ι, liftι_ι]

private theorem liftι_liftSym (a : U) : liftι R L (liftSym R L a) = a :=
  AlgHom.congr_fun (liftι_comp_liftSym R L) a

/-- **The canonical map of an abelian Lie algebra into its enveloping algebra exhibits the
enveloping algebra as the symmetric algebra.** The two universal properties describe the same
object: an `R`-linear map out of `L` into a commutative `R`-algebra is the same thing as a Lie
algebra homomorphism, because the bracket on `L` and the commutator on the target both vanish. -/
theorem isSymmetricAlgebra_ι :
    IsSymmetricAlgebra ((_root_.UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U) : L →ₗ[R] U) :=
  Function.bijective_iff_has_inverse.mpr ⟨liftSym R L, liftSym_liftι R L, liftι_liftSym R L⟩

/-- **The symmetric algebra of an abelian Lie algebra is its enveloping algebra**, as an algebra
isomorphism `S(L) ≃ₐ[R] U(L)` carrying the canonical generators to the canonical generators. -/
noncomputable def symmetricAlgebraEquiv : SymmetricAlgebra R L ≃ₐ[R] U :=
  (isSymmetricAlgebra_ι R L).equiv

/-- The comparison isomorphism sends the canonical generator `SymmetricAlgebra.ι R L x` of `S(L)`
to the canonical generator `UniversalEnvelopingAlgebra.ι R x` of `U(L)`. -/
@[simp]
theorem symmetricAlgebraEquiv_ι (x : L) :
    symmetricAlgebraEquiv R L (SymmetricAlgebra.ι R L x) =
      _root_.UniversalEnvelopingAlgebra.ι R x :=
  SymmetricAlgebra.lift_ι_apply _ x

/-- The inverse of the comparison isomorphism sends the canonical generator
`UniversalEnvelopingAlgebra.ι R x` of `U(L)` back to `SymmetricAlgebra.ι R L x`. This is the form
to quote by hand; the `simp`-normal form is
`TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι'`, because `simp` rewrites `ι` to
`mkAlgHom` by `UniversalEnvelopingAlgebra.ι_apply`. -/
theorem symmetricAlgebraEquiv_symm_ι (x : L) :
    (symmetricAlgebraEquiv R L).symm (_root_.UniversalEnvelopingAlgebra.ι R x) =
      SymmetricAlgebra.ι R L x :=
  (isSymmetricAlgebra_ι R L).equiv_symm_apply x

/-- `TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι` with its left-hand side in
`simp`-normal form: the `simp` lemma `UniversalEnvelopingAlgebra.ι_apply` unfolds `ι R x` to
`mkAlgHom R L (TensorAlgebra.ι R x)`, so this is the shape `simp` actually meets. -/
@[simp]
theorem symmetricAlgebraEquiv_symm_ι' (x : L) :
    (symmetricAlgebraEquiv R L).symm
        (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      SymmetricAlgebra.ι R L x := by
  simpa using symmetricAlgebraEquiv_symm_ι R L x

/-- **The comparison isomorphism matches the two filtrations by word length**: an element of `U(L)`
has PBW filtration degree at most `k` exactly when its image in `S(L)` has degree at most `k`, the
degree filtration of `S(L)` being the word filtration of its generator map. -/
@[simp]
theorem symmetricAlgebraEquiv_symm_mem_wordFiltration_iff {k : ℕ} {u : U} :
    (symmetricAlgebraEquiv R L).symm u ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι R L) k ↔
      u ∈ pbwFiltration R L k := by
  rw [pbwFiltration_def]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa using TauCeti.Algebra.map_mem_wordFiltration (SymmetricAlgebra.ι R L)
      (symmetricAlgebraEquiv R L).toAlgHom (_root_.UniversalEnvelopingAlgebra.ι R).toLinearMap
      (fun m ↦ by
        simpa using TauCeti.Algebra.apply_mem_wordFiltration_one
          (_root_.UniversalEnvelopingAlgebra.ι R).toLinearMap m) hu
  · exact TauCeti.Algebra.map_mem_wordFiltration (_root_.UniversalEnvelopingAlgebra.ι R).toLinearMap
      (symmetricAlgebraEquiv R L).symm.toAlgHom (SymmetricAlgebra.ι R L)
      (fun m ↦ by
        simpa [symmetricAlgebraEquiv_symm_ι] using
          TauCeti.Algebra.apply_mem_wordFiltration_one (SymmetricAlgebra.ι R L) m) hu

/-- The comparison isomorphism matches the steps preceding degree `k` of the PBW filtration of
`U(L)` and of the degree filtration of `S(L)`. -/
@[simp]
theorem symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff {k : ℕ} {u : U} :
    (symmetricAlgebraEquiv R L).symm u ∈
        TauCeti.Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι R L) k ↔
      u ∈ pbwFiltrationPrevious R L k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [TauCeti.Algebra.wordFiltrationPrevious_succ, pbwFiltrationPrevious_succ,
      symmetricAlgebraEquiv_symm_mem_wordFiltration_iff]

/-- The comparison isomorphism sends an element of `S(L)` of degree at most `k` exactly into PBW
filtration degree `k` of `U(L)`. -/
@[simp]
theorem symmetricAlgebraEquiv_mem_pbwFiltration_iff {k : ℕ} {a : SymmetricAlgebra R L} :
    symmetricAlgebraEquiv R L a ∈ pbwFiltration R L k ↔
      a ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι R L) k := by
  rw [← symmetricAlgebraEquiv_symm_mem_wordFiltration_iff, AlgEquiv.symm_apply_apply]

/-- The comparison isomorphism matches the steps preceding degree `k` of the degree filtration of
`S(L)` and of the PBW filtration of `U(L)`. -/
@[simp]
theorem symmetricAlgebraEquiv_mem_pbwFiltrationPrevious_iff {k : ℕ} {a : SymmetricAlgebra R L} :
    symmetricAlgebraEquiv R L a ∈ pbwFiltrationPrevious R L k ↔
      a ∈ TauCeti.Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι R L) k := by
  rw [← symmetricAlgebraEquiv_symm_mem_wordFiltrationPrevious_iff, AlgEquiv.symm_apply_apply]

/-- **The canonical map of an abelian Lie algebra into its enveloping algebra is injective.** Under
the comparison it is the canonical map `L → S(L)`, which is injective for every module. For a
general Lie algebra injectivity is instead a corollary of the Poincaré--Birkhoff--Witt theorem,
which over a commutative ring needs `L` to be free (or at least projective) as an `R`-module. -/
theorem ι_injective_of_isLieAbelian :
    Function.Injective (_root_.UniversalEnvelopingAlgebra.ι R : L → U) := fun x y h ↦
  SymmetricAlgebra.ι_injective R L <| by
    rw [← symmetricAlgebraEquiv_symm_ι R L x, ← symmetricAlgebraEquiv_symm_ι R L y, h]

/-- The enveloping algebra of an abelian Lie algebra which is free as a module is free as a
module. -/
instance instModuleFree [Module.Free R L] : Module.Free R U :=
  Module.Free.of_equiv (symmetricAlgebraEquiv R L).toLinearEquiv

/-! ### The monomial basis -/

variable {κ : Type w}

/-- **The enveloping algebra of an abelian Lie algebra with a basis is a polynomial algebra** on
that basis. -/
noncomputable def mvPolynomialEquiv (b : Basis κ R L) : MvPolynomial κ R ≃ₐ[R] U :=
  (SymmetricAlgebra.equivMvPolynomial b).symm.trans (symmetricAlgebraEquiv R L)

/-- The polynomial identification first passes to the symmetric algebra through the inverse of the
polynomial equivalence induced by `b`. -/
theorem mvPolynomialEquiv_apply (b : Basis κ R L) (p : MvPolynomial κ R) :
    mvPolynomialEquiv R L b p =
      symmetricAlgebraEquiv R L ((SymmetricAlgebra.equivMvPolynomial b).symm p) :=
  (rfl)

/-- The polynomial identification sends the variable `X i` to the canonical generator `ι R (b i)`
of `U(L)`. -/
@[simp]
theorem mvPolynomialEquiv_X (b : Basis κ R L) (i : κ) :
    mvPolynomialEquiv R L b (MvPolynomial.X i) = _root_.UniversalEnvelopingAlgebra.ι R (b i) := by
  simp [mvPolynomialEquiv]

/-- The inverse of the polynomial identification sends the canonical generator `ι R (b i)` of
`U(L)` back to the variable `X i`. This is the form to quote by hand; the `simp`-normal form is
`TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_symm_ι'`, because `simp` rewrites `ι` to
`mkAlgHom` by `UniversalEnvelopingAlgebra.ι_apply`. -/
theorem mvPolynomialEquiv_symm_ι (b : Basis κ R L) (i : κ) :
    (mvPolynomialEquiv R L b).symm (_root_.UniversalEnvelopingAlgebra.ι R (b i)) =
      MvPolynomial.X i :=
  (mvPolynomialEquiv R L b).symm_apply_eq.mpr (mvPolynomialEquiv_X R L b i).symm

/-- `TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv_symm_ι` with its left-hand side in
`simp`-normal form: the `simp` lemma `UniversalEnvelopingAlgebra.ι_apply` unfolds `ι R (b i)` to
`mkAlgHom R L (TensorAlgebra.ι R (b i))`, so this is the shape `simp` actually meets. -/
@[simp]
theorem mvPolynomialEquiv_symm_ι' (b : Basis κ R L) (i : κ) :
    (mvPolynomialEquiv R L b).symm
        (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (b i))) =
      MvPolynomial.X i := by
  simpa using mvPolynomialEquiv_symm_ι R L b i

/-- **A homogeneous polynomial of degree `k` has PBW filtration degree at most `k`**: under the
polynomial identification of `U(L)` defined by a basis of the abelian Lie algebra `L`, a
polynomial homogeneous of degree `k` in the basis vectors lies in the `k`-th step of the PBW
filtration. -/
theorem mvPolynomialEquiv_mem_pbwFiltration (b : Basis κ R L) {k : ℕ} {p : MvPolynomial κ R}
    (hp : p.IsHomogeneous k) : mvPolynomialEquiv R L b p ∈ pbwFiltration R L k := by
  rw [mvPolynomialEquiv_apply, symmetricAlgebraEquiv_mem_pbwFiltration_iff]
  exact TauCeti.Algebra.range_pow_le_wordFiltration _ k
    (SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule b hp)

/-- **A homogeneous polynomial of degree `k` has PBW filtration degree exactly `k`, unless it
is zero**: under the polynomial identification of `U(L)` defined by a basis of the abelian Lie
algebra `L`, a polynomial homogeneous of degree `k` lies in the step of the PBW filtration
preceding degree `k` only if it vanishes. -/
theorem mvPolynomialEquiv_mem_pbwFiltrationPrevious_iff (b : Basis κ R L) {k : ℕ}
    {p : MvPolynomial κ R} (hp : p.IsHomogeneous k) :
    mvPolynomialEquiv R L b p ∈ pbwFiltrationPrevious R L k ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]; exact zero_mem _⟩
  rw [mvPolynomialEquiv_apply, symmetricAlgebraEquiv_mem_pbwFiltrationPrevious_iff] at h
  simpa using Submodule.disjoint_def.mp
    (TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious k) _
    (SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule b hp) h

/-- The polynomial identification is evaluation of a polynomial at the canonical generators. -/
theorem mvPolynomialEquiv_toAlgHom (b : Basis κ R L) :
    (mvPolynomialEquiv R L b : MvPolynomial κ R →ₐ[R] U) =
      MvPolynomial.aeval fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) :=
  MvPolynomial.algHom_ext fun i ↦ by simp

/-- **The monomials in a basis of an abelian Lie algebra are a basis of its enveloping algebra.**
This is the Poincaré--Birkhoff--Witt ordered-monomial theorem in the abelian case, where a monomial
is determined by its exponent function because the generators commute. -/
noncomputable def basisMonomials (b : Basis κ R L) : Basis (κ →₀ ℕ) R U :=
  b.symmetricAlgebra.map (symmetricAlgebraEquiv R L).toLinearEquiv

/-- The monomial basis vector at an exponent function `n` is the monomial `∏ᵢ ι (b i) ^ nᵢ` in the
canonical generators. -/
@[simp]
theorem basisMonomials_apply (b : Basis κ R L) (n : κ →₀ ℕ) :
    basisMonomials R L b n = n.prod fun i k ↦ _root_.UniversalEnvelopingAlgebra.ι R (b i) ^ k := by
  simp [basisMonomials, Basis.symmetricAlgebra, MvPolynomial.monomial_eq, map_finsuppProd]

end TauCeti.UniversalEnvelopingAlgebra
