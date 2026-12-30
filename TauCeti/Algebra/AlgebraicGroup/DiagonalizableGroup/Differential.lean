/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Differentiated actions of diagonalizable groups

Let `π : H →ₐc[R] R[X]` be the coordinate morphism of a homomorphism `D(X) → G`, and let
`V` be a representation of `G`. A tangent vector `d` of `D(X)` acts on the `x`-weight space
of `V` by the scalar `d(x)`. Thus, over a field, every tangent vector coming from `D(X)`
acts diagonally, and in particular semisimply, on `V`.

These results apply to the differentiated action of a split central torus on a rational
representation. They require neither finite dimension nor characteristic zero. The weight
formula works over any commutative ring and even for a commutative monoid `X`, without an
antipode. In positive characteristic distinct characters can have the same differential;
the weight-space inclusion in an eigenspace need not be an equality. On a torsion-free comodule
over a domain, equality holds whenever the tangent vector separates characters
(`weightSpace_eq_eigenspace_differential_of_injective`); it is enough that it separates a set of
characters containing all the weights (`weightSpace_eq_eigenspace_differential_of_injOn`).

The differential of a cocharacter `ψ` of `D(X)` takes the value `⟨x, ψ⟩` on a character `x`
(`BialgHom.algEquivSelf_derivationComp_cocharacter`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2 and I.7.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 22.
-/

public section

open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

variable {R H X V : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
variable [CommMonoid X] [AddCommGroup V] [Module R V] [Comodule R H V]

variable (V)

/-- A tangent vector from a diagonalizable group acts on a character space by the
differential of that character. -/
theorem differential_of_mem_weightSpace (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X)
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R))
    {x : X} {v : V} (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.differential (R := R) (H := H) (M := V) (derivationComp π d) v =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R
        (d (MonoidAlgebra.single x 1)) • v := by
  rw [← Comodule.differential_corestrict V π d v]
  let _ : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  simp only [Comodule.differential_apply, Comodule.corestrict_coact_apply, mem_weightSpace.mp hv]
  simp

/-- Character spaces lie in the corresponding eigenspaces of the differentiated action.
Different character spaces may have the same eigenvalue. -/
theorem weightSpace_le_eigenspace_differential (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X)
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R)) (x : X) :
    weightSpace V π.toCoalgHom x ≤
      Module.End.eigenspace
        (Comodule.differential (R := R) (H := H) (M := V) (derivationComp π d))
        (Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R
          (d (MonoidAlgebra.single x 1))) := by
  intro v hv
  exact Module.End.mem_eigenspace_iff.mpr (differential_of_mem_weightSpace V π d hv)

/-- The eigenspaces of any tangent vector from a diagonalizable group span the representation.
No finiteness or algebraic-closure assumption is needed. -/
theorem iSup_eigenspace_differential_eq_top (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X)
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R)) :
    ⨆ μ : R, Module.End.eigenspace
      (Comodule.differential (R := R) (H := H) (M := V) (derivationComp π d)) μ = ⊤ := by
  classical
  apply top_unique
  rw [← (isInternal_weightSpace V π.toCoalgHom).submodule_iSup_eq_top]
  refine iSup_le fun x ↦ (weightSpace_le_eigenspace_differential V π d x).trans ?_
  exact le_iSup _ _

/-- The differential of the trivial character is zero. -/
@[simp↓]
theorem _root_.Derivation.algEquivSelf_apply_single_one {R B X : Type*} [CommSemiring R]
    [Ring B] [Algebra R B] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B)) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
      (d (MonoidAlgebra.single 1 1)) = 0 := by
  rw [← MonoidAlgebra.one_def, d.map_one_eq_zero, map_zero]

/-- The differential of a product of characters is the sum of their differentials. -/
theorem _root_.Derivation.algEquivSelf_apply_single_mul {R B X : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B))
    (x y : X) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single (x * y) 1)) =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
          (d (MonoidAlgebra.single x 1)) +
        Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
          (d (MonoidAlgebra.single y 1)) := by
  have h : MonoidAlgebra.single (x * y) (1 : R) =
      MonoidAlgebra.single x 1 * MonoidAlgebra.single y 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [h, Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, add_comm]
  simp only [MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one, one_mul]

/-- When a tangent vector of `D(X)` separates the characters of a set `s` in a domain `R`, `V` is
torsion-free, and every character outside `s` has zero character space in `V`, the character space
of each character in `s` equals the corresponding eigenspace of the differentiated action. -/
theorem weightSpace_eq_eigenspace_differential_of_injOn [IsDomain R] [Module.IsTorsionFree R V]
    (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R))
    {s : Set X} (hs : ∀ x ∉ s, weightSpace V π.toCoalgHom x = ⊥)
    (hd : s.InjOn fun x : X ↦ Bialgebra.CounitAlgebra.algEquivSelf R
      (MonoidAlgebra R X) R (d (MonoidAlgebra.single x 1))) {x : X} (hx : x ∈ s) :
    weightSpace V π.toCoalgHom x =
      Module.End.eigenspace (Comodule.differential (R := R) (H := H) (M := V) (derivationComp π d))
        (Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R
          (d (MonoidAlgebra.single x 1))) := by
  classical
  have htop : ⨆ y : s, weightSpace V π.toCoalgHom y = ⊤ := by
    rw [← (isInternal_weightSpace V π.toCoalgHom).submodule_iSup_eq_top]
    refine le_antisymm (iSup_le fun y ↦ le_iSup _ _) (iSup_le fun y ↦ ?_)
    by_cases hy : y ∈ s
    · exact le_iSup (fun y : s ↦ weightSpace V π.toCoalgHom y) ⟨y, hy⟩
    · exact (hs y hy).trans_le bot_le
  exact congrFun ((((Comodule.differential (R := R) (H := H) (M := V)
    (derivationComp π d)).eigenspaces_iSupIndep.comp hd.injective).le_iff_eq_of_iSup_eq_top
    htop).mp fun y ↦ weightSpace_le_eigenspace_differential V π d y) ⟨x, hx⟩

/-- When a tangent vector of `D(X)` separates characters in a domain `R` and `V` is torsion-free,
each character space equals the corresponding eigenspace of the differentiated action. -/
theorem weightSpace_eq_eigenspace_differential_of_injective [IsDomain R] [Module.IsTorsionFree R V]
    (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R))
    (hd : Function.Injective fun x : X ↦ Bialgebra.CounitAlgebra.algEquivSelf R
      (MonoidAlgebra R X) R (d (MonoidAlgebra.single x 1))) (x : X) :
    weightSpace V π.toCoalgHom x =
      Module.End.eigenspace (Comodule.differential (R := R) (H := H) (M := V) (derivationComp π d))
        (Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R
          (d (MonoidAlgebra.single x 1))) :=
  weightSpace_eq_eigenspace_differential_of_injOn V π d (s := Set.univ)
    (fun x hx ↦ (hx (Set.mem_univ x)).elim) hd.injOn (Set.mem_univ x)

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Bialgebra k A]
variable [Module k V] [Comodule k A V]

/-- Every tangent vector from a diagonalizable group acts semisimply in every rational
representation, including representations of infinite dimension. -/
theorem isSemisimple_differential (π : A →ₐc[k] MonoidAlgebra k X)
    (d : Derivation k (MonoidAlgebra k X)
      (Bialgebra.CounitAlgebra k (MonoidAlgebra k X) k)) :
    Module.End.IsSemisimple
      (Comodule.differential (R := k) (H := A) (M := V) (derivationComp π d)) :=
  isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_differential_eq_top V π d)

end TauCeti.DiagonalizableGroup

/-- **The differential of a cocharacter is the pairing with characters.** Let `ψ` be a cocharacter
of `D(X)` and `π` the coordinate morphism of a homomorphism `D(X) → G`. If the function `h` on `G`
restricts to the character `x` of `D(X)`, then the derivative of `h` along the tangent vector `b`
of `𝔾ₘ` under `𝔾ₘ → D(X) → G` is `⟨x, ψ⟩ b`. -/
theorem BialgHom.algEquivSelf_derivationComp_cocharacter {R H X B : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [Ring B] [Algebra R B]
    (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) (b : B) {h : H} {x : X}
    (hh : π h = MonoidAlgebra.single x 1) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R H B
        (TauCeti.derivationComp (B := B) (π.cocharacter ψ)
          (TauCeti.MultiplicativeGroup.tangentLinearEquiv.symm b) h) =
      TauCeti.DiagonalizableGroup.pairing x ψ • b := by
  have hc : π.cocharacter ψ h =
      LaurentPolynomial.T (TauCeti.DiagonalizableGroup.pairing x ψ) := by
    rw [← BialgHom.cocharacter_id_comp, BialgHom.comp_apply, hh, BialgHom.cocharacter_id_single,
      TauCeti.DiagonalizableGroup.pairing_def, LaurentPolynomial.T]
  rw [TauCeti.algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, hc,
    TauCeti.MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]
