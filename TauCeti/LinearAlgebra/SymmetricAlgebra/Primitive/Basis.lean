/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
public import TauCeti.Algebra.MvPolynomial.Additive

/-!
# Primitive elements of the symmetric algebra of a free module

Let `M` be a free `R`-module with basis `b : Basis κ R M`. Its symmetric algebra is the polynomial
algebra `R[x_i : i ∈ κ]` on the generators `x_i = ι R M (b i)`
(`SymmetricAlgebra.equivMvPolynomial`), and with its comultiplication `Δ x_i = x_i ⊗ 1 + 1 ⊗ x_i`
it is the coordinate bialgebra of the vector group `𝔾ₐ^κ`.

Identifying the tensor square with the polynomial algebra on two copies `x_i`, `y_i` of the
variables (`SymmetricAlgebra.tensorEquivMvPolynomial`), the comultiplication sends `f(x)` to
`f(x + y)`. So `f(x)` is primitive exactly when `f` is additive in the sense of
`MvPolynomial.IsAdditive`, and over a ring in which a prime `p` vanishes, exactly when `f` is a
p-polynomial, an `R`-linear combination of the monomials `x_i ^ p ^ e`
(`MvPolynomial.isAdditive_iff_isPPolynomial`).

A bialgebra map `φ : Sym(N) → Sym(M)` is determined by the primitive elements `φ(ι R N n)`
(`SymmetricAlgebra.liftBialgHom`). When `N` has a basis `c : Basis η R N`, the homomorphisms of
vector groups `𝔾ₐ^κ → 𝔾ₐ^η` therefore correspond to the families, indexed by `η`, of
p-polynomials in the variables `x_i`, `i ∈ κ` (`SymmetricAlgebra.bialgHomEquivPPolynomial`). For
`N = R` this says that the homomorphisms `𝔾ₐⁿ → 𝔾ₐ` are the p-polynomials in `n` variables.
This generalises the rank-one computation `SymmetricAlgebra.isPrimitiveElem_iff_mem_span_ι_one_pow`.

## Main declarations

* `SymmetricAlgebra.tensorEquivMvPolynomial`: `Sym(M) ⊗ Sym(M) ≃ R[x_i, y_i : i ∈ κ]`.
* `SymmetricAlgebra.tensorEquivMvPolynomial_comul`: the comultiplication is `f(x) ↦ f(x + y)`.
* `SymmetricAlgebra.isPrimitiveElem_iff_isAdditive`: `f(x)` is primitive exactly when `f` is
  additive.
* `SymmetricAlgebra.isPrimitiveElem_iff_isPPolynomial`: if `p = 0` in `R`, `f(x)` is primitive
  exactly when `f` is a p-polynomial.
* `SymmetricAlgebra.isPrimitiveElem_iff_mem_span_ι_pow`: the same, as membership in the span of
  the powers `x_i ^ p ^ e`.
* `SymmetricAlgebra.bialgHomEquivPPolynomial`: if `p = 0` in `R`, bialgebra maps
  `Sym(N) → Sym(M)` are the families of p-polynomials indexed by a basis of `N`.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46, Soc. Math. France (2015), 159–192, Proposition 1.6.
* J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Cambridge
  University Press, 2017, Chapter 14.
-/

public section

open Module TensorProduct Bialgebra Coalgebra MvPolynomial

namespace SymmetricAlgebra

variable {κ R M : Type*}

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The tensor square of the symmetric algebra of a free module with basis `b : Basis κ R M` is the
polynomial algebra on two copies of the variables: the left factor gives the variables
`X (Sum.inl i)` and the right factor the variables `X (Sum.inr i)`. -/
noncomputable def tensorEquivMvPolynomial (b : Basis κ R M) :
    SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R M ≃ₐ[R] MvPolynomial (κ ⊕ κ) R :=
  (Algebra.TensorProduct.congr (equivMvPolynomial b) (equivMvPolynomial b)).trans
    (tensorEquivSum R κ κ R)

/-- Under `tensorEquivMvPolynomial`, a pure tensor `a ⊗ c` corresponds to `a(x) * c(y)`. -/
@[simp]
theorem tensorEquivMvPolynomial_tmul (b : Basis κ R M) (a c : SymmetricAlgebra R M) :
    tensorEquivMvPolynomial b (a ⊗ₜ[R] c) =
      rename Sum.inl (equivMvPolynomial b a) * rename Sum.inr (equivMvPolynomial b c) := by
  have hl : ∀ f : MvPolynomial κ R, tensorEquivSum R κ κ R (f ⊗ₜ[R] 1) = rename Sum.inl f := by
    intro f
    have h : ((tensorEquivSum R κ κ R).toAlgHom.comp Algebra.TensorProduct.includeLeft :
        MvPolynomial κ R →ₐ[R] MvPolynomial (κ ⊕ κ) R) = rename Sum.inl :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    exact congr($h f)
  have hr : ∀ f : MvPolynomial κ R, tensorEquivSum R κ κ R (1 ⊗ₜ[R] f) = rename Sum.inr f := by
    intro f
    have h : ((tensorEquivSum R κ κ R).toAlgHom.comp Algebra.TensorProduct.includeRight :
        MvPolynomial κ R →ₐ[R] MvPolynomial (κ ⊕ κ) R) = rename Sum.inr :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    exact congr($h f)
  have hac : equivMvPolynomial b a ⊗ₜ[R] equivMvPolynomial b c =
      (equivMvPolynomial b a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] equivMvPolynomial b c) := by
    simp
  rw [tensorEquivMvPolynomial, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, hac, map_mul, hl, hr]

/-- **The comultiplication of the vector group in coordinates.** Under `tensorEquivMvPolynomial`,
the comultiplication of `Sym(M)` sends `f(x)` to `f(x + y)`. -/
theorem tensorEquivMvPolynomial_comul (b : Basis κ R M) (a : SymmetricAlgebra R M) :
    tensorEquivMvPolynomial b (comul (R := R) a) =
      aeval (fun i ↦ (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (κ ⊕ κ) R))
        (equivMvPolynomial b a) := by
  have h : ((tensorEquivMvPolynomial b).toAlgHom.comp (comulAlgHom R (SymmetricAlgebra R M)) :
      SymmetricAlgebra R M →ₐ[R] MvPolynomial (κ ⊕ κ) R) =
      (aeval fun i ↦ (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (κ ⊕ κ) R)).comp
        (equivMvPolynomial b).toAlgHom :=
    algHom_ext <| b.ext fun i ↦ by simp [comulAlgHom_apply, comul_ι]
  simpa [comulAlgHom_apply] using congr($h a)

/-- An element `f(x)` of the symmetric algebra of a free module, written as a polynomial `f` in the
basis vectors, is primitive exactly when `f(x + y) = f(x) + f(y)`. -/
theorem isPrimitiveElem_iff_isAdditive [IsCancelAdd R] (b : Basis κ R M)
    {a : SymmetricAlgebra R M} :
    IsPrimitiveElem R a ↔ (equivMvPolynomial b a).IsAdditive := by
  let : IsCancelAdd (SymmetricAlgebra R M) :=
    (equivMvPolynomial b).injective.isCancelAdd _ (map_add _)
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, ← (tensorEquivMvPolynomial b).injective.eq_iff,
    tensorEquivMvPolynomial_comul, isAdditive_def, map_add, tensorEquivMvPolynomial_tmul,
    tensorEquivMvPolynomial_tmul, map_one, map_one, map_one, one_mul, mul_one, add_comm]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommMonoid M] [Module R M] (p : ℕ) [Fact p.Prime]

/-- **The primitive elements of a polynomial bialgebra are the p-polynomials.** Over a ring in
which a prime `p` vanishes, an element `f(x)` of the symmetric algebra of a free module, written
as a polynomial `f` in the basis vectors, is primitive exactly when `f` is a p-polynomial. -/
theorem isPrimitiveElem_iff_isPPolynomial (hR : (p : R) = 0) (b : Basis κ R M)
    {a : SymmetricAlgebra R M} :
    IsPrimitiveElem R a ↔ (equivMvPolynomial b a).IsPPolynomial p := by
  rw [isPrimitiveElem_iff_isAdditive b, isAdditive_iff_isPPolynomial hR]

/-- Over a ring in which a prime `p` vanishes, the primitive elements of the symmetric algebra of a
free module with basis `b` are the `R`-linear combinations of the powers `ι R M (b i) ^ p ^ e`. -/
theorem isPrimitiveElem_iff_mem_span_ι_pow (hR : (p : R) = 0) (b : Basis κ R M)
    {a : SymmetricAlgebra R M} :
    IsPrimitiveElem R a ↔
      a ∈ Submodule.span R (Set.range fun x : κ × ℕ ↦ ι R M (b x.1) ^ p ^ x.2) := by
  have hspan : Submodule.span R (Set.range fun x : κ × ℕ ↦ ι R M (b x.1) ^ p ^ x.2) =
      (Submodule.span R (Set.range fun x : κ × ℕ ↦ (X x.1 : MvPolynomial κ R) ^ p ^ x.2)).map
        ((equivMvPolynomial b).symm.toLinearEquiv : _ →ₗ[R] _) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp
  rw [isPrimitiveElem_iff_isPPolynomial p hR b, isPPolynomial_iff_mem_span, hspan,
    Submodule.mem_map_equiv]
  simp

end CommRing

section BialgHom

variable {η N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  (p : ℕ) [Fact p.Prime]

/-- **Homomorphisms of vector groups are p-polynomials.** Over a ring in which a prime `p`
vanishes, let `M` and `N` be free with bases `b : Basis κ R M` and `c : Basis η R N`. A bialgebra
map `φ : Sym(N) → Sym(M)`, that is, a homomorphism of vector groups `𝔾ₐ^κ → 𝔾ₐ^η`, is determined by
the images `φ(ι R N (c i))` of the coordinates, and these are p-polynomials in the coordinates of
`𝔾ₐ^κ`; every family of p-polynomials arises from exactly one `φ`. -/
noncomputable def bialgHomEquivPPolynomial (hR : (p : R) = 0) (b : Basis κ R M)
    (c : Basis η R N) :
    (SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M) ≃
      (η → {f : MvPolynomial κ R // f.IsPPolynomial p}) where
  toFun φ i := ⟨equivMvPolynomial b (φ (ι R N (c i))),
    (isPrimitiveElem_iff_isPPolynomial p hR b).1 (by simpa using (isPrimitiveElem_ι (c i)).map φ)⟩
  invFun F := liftBialgHom (c.constr R fun i ↦ (equivMvPolynomial b).symm (F i)) fun n ↦ by
    have hn : c.constr R (fun i ↦ (equivMvPolynomial b).symm (F i)) n ∈
        Submodule.span R (Set.range fun i ↦ (equivMvPolynomial b).symm (F i).val) := by
      rw [← c.constr_range R]
      exact LinearMap.mem_range_self _ n
    refine mem_skewPrimitive.1 (Submodule.span_le.2 ?_ hn)
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_skewPrimitive, ← IsPrimitiveElem,
      isPrimitiveElem_iff_isPPolynomial p hR b, AlgEquiv.apply_symm_apply]
    exact (F i).property
  left_inv φ := by
    apply BialgHom.coe_toAlgHom_injective
    apply algHom_ext
    refine c.ext fun i ↦ ?_
    simp
  right_inv F := by
    ext i : 1
    simp

@[simp]
theorem coe_bialgHomEquivPPolynomial_apply (hR : (p : R) = 0) (b : Basis κ R M)
    (c : Basis η R N) (φ : SymmetricAlgebra R N →ₐc[R] SymmetricAlgebra R M) (i : η) :
    (bialgHomEquivPPolynomial p hR b c φ i : MvPolynomial κ R) =
      equivMvPolynomial b (φ (ι R N (c i))) :=
  (rfl)

@[simp]
theorem bialgHomEquivPPolynomial_symm_apply_ι (hR : (p : R) = 0) (b : Basis κ R M)
    (c : Basis η R N) (F : η → {f : MvPolynomial κ R // f.IsPPolynomial p}) (i : η) :
    (bialgHomEquivPPolynomial p hR b c).symm F (ι R N (c i)) =
      (equivMvPolynomial b).symm (F i) := by
  simp [bialgHomEquivPPolynomial]

end BialgHom

end SymmetricAlgebra
