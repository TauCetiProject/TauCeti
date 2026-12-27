/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# Galois cohomology of split tori

The diagonalizable group `D(M)` over `k` has the coordinate Hopf algebra `k[M]`, and its group of
`L`-valued points is the group of characters `M →* Lˣ`, on which `Gal(L/k)` acts through the values.
If `M` is a free abelian group, a cocycle with values in the characters is a family of cocycles with
values in `Lˣ`, one for each element of a basis of `M`. So Hilbert 90 gives
`H¹(Gal(L/k), D(M)(L)) = 1` for each Galois extension `L/k` of fields, finite or infinite.

## Main definitions

* `TauCeti.GaloisPoints.characterEquiv`: the isomorphism of `D(M)(L)` with `M →* Lˣ`.

## Main results

* `TauCeti.GaloisPoints.characterEquiv_smul_apply`: `characterEquiv` is Galois-equivariant.
* `TauCeti.GaloisPoints.subsingleton_nonabelianH1_monoidAlgebra`: for a Galois extension `L/k` of
  fields and a free abelian group `M` of any rank, `H¹(Gal(L/k), D(M)(L))` is trivial.
* `TauCeti.splitTorusCommHopfAlgProperty.subsingleton_nonabelianH1`: for a Galois extension `L/k`
  of fields and a split torus `T` of finite rank over `k`, `H¹(Gal(L/k), T(L))` is trivial.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter II, §1.2, Proposition 1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

namespace GaloisPoints

section Characters

variable (k M L : Type*) [CommSemiring k] [Group M] [CommSemiring L] [Algebra k L]

/-- The `L`-valued points of the diagonalizable group `D(M)` over `k`, with coordinate Hopf algebra
`k[M]`, are the characters `M →* Lˣ`. -/
noncomputable def characterEquiv : GaloisPoints k (MonoidAlgebra k M) L ≃* (M →* Lˣ) :=
  (equiv k (MonoidAlgebra k M) L).symm.trans DiagonalizableGroup.pointsMulEquiv

variable {k M L}

/-- The character of a point `x` takes at `m` the value of `x` at the group-like element `m`. -/
@[simp]
theorem characterEquiv_apply_coe (x : GaloisPoints k (MonoidAlgebra k M) L) (m : M) :
    (characterEquiv k M L x m : L) =
      ((equiv k (MonoidAlgebra k M) L).symm x).ofConv (MonoidAlgebra.single m 1) := by
  rw [characterEquiv, MulEquiv.trans_apply, DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.charOfPoint_apply_coe]

/-- The point of a character `χ` is the algebra homomorphism `k[M] → L` that extends `χ`. -/
@[simp]
theorem ofConv_equiv_symm_characterEquiv_symm (χ : M →* Lˣ) :
    ((equiv k (MonoidAlgebra k M) L).symm ((characterEquiv k M L).symm χ)).ofConv =
      DiagonalizableGroup.point χ := by
  rw [characterEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_apply_apply,
    DiagonalizableGroup.pointsMulEquiv_symm_apply, ofConv_toConv]

/-- The Galois action on the points of `D(M)` is the action on the values of the characters. -/
@[simp]
theorem characterEquiv_smul_apply (σ : L ≃ₐ[k] L) (x : GaloisPoints k (MonoidAlgebra k M) L)
    (m : M) : characterEquiv k M L (σ • x) m = σ • characterEquiv k M L x m := by
  ext
  simp [AlgEquiv.smul_units_def]

/-- The homomorphism `D(N) → D(M)` of a group homomorphism `φ : M →* N` is the restriction of
characters along `φ`. -/
@[simp]
theorem characterEquiv_map {N : Type*} [Group N] (φ : M →* N)
    (x : GaloisPoints k (MonoidAlgebra k N) L) :
    characterEquiv k M L (map L (MonoidAlgebra.mapDomainBialgHom k φ) x) =
      (characterEquiv k N L x).comp φ := by
  ext
  simp

end Characters

section Cohomology

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- If the affine groups with coordinate Hopf algebras `A` and `B` are isomorphic and `H¹` is
trivial for `B`, then it is trivial for `A`. -/
theorem subsingleton_nonabelianH1_of_bialgEquiv {A B : Type*} [Semiring A]
    [_root_.HopfAlgebra k A] [Semiring B] [_root_.HopfAlgebra k B] (e : A ≃ₐc[k] B)
    [Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k B L))] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k A L)) :=
  (NonabelianH1.map_leftInverse (ψ := .id _) (ψ' := .id _) (φ := map L e.symm.toBialgHom)
    (φ' := map L e.toBialgHom) (fun σ x ↦ map_smul _ σ x) (fun σ x ↦ map_smul _ σ x)
    (fun _ ↦ rfl) fun x ↦ by ext; simp).injective.subsingleton

variable (k L) in
/-- **Hilbert 90 for split tori.** For a Galois extension `L/k`, finite or infinite, and a free
abelian group `M` of any rank, `H¹(Gal(L/k), D(M)(L))` is trivial. -/
instance subsingleton_nonabelianH1_monoidAlgebra [IsGalois k L] (M : Type*) [CommGroup M]
    [Module.Free ℤ (Additive M)] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k (MonoidAlgebra k M) L)) := by
  refine subsingleton_of_forall_eq 1 fun c ↦ c.induction_on fun f ↦ ?_
  let b := Module.Free.chooseBasis ℤ (Additive M)
  -- Each basis element gives a cocycle in `Lˣ`, which is a coboundary by Hilbert 90.
  have hf i : ∃ x : Lˣ, ∀ σ : L ≃ₐ[k] L,
      σ • x / x = characterEquiv k M L (f σ) (b i).toMul := by
    refine isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant (fun σ τ ↦ ?_) ?_
    · rw [f.apply_mul, map_mul, mul_apply, characterEquiv_smul_apply, mul_comm]
    · exact ((IsLocallyConstant.iff_continuous _).2 f.continuous).comp
        fun x ↦ characterEquiv k M L x (b i).toMul
  choose x hx using hf
  -- The resulting units are the values on the basis of one character `χ`.
  let χ : M →* Lˣ :=
    MonoidHom.toAdditive.symm (b.constr ℤ fun i ↦ Additive.ofMul (x i)).toAddMonoidHom
  have hχ i : χ (b i).toMul = x i := congrArg Additive.toMul (b.constr_basis ℤ _ i)
  refine NonabelianH1.mk_eq_one_iff.2 ⟨(characterEquiv k M L).symm χ, fun σ ↦
    (characterEquiv k M L).injective <| MonoidHom.toAdditive.injective <|
      AddMonoidHom.toIntLinearMap_injective <| b.ext fun i ↦ congrArg Additive.ofMul ?_⟩
  -- `h` is the goal, written with the characters instead of the additive maps made from them.
  have h : characterEquiv k M L (f σ) (b i).toMul = characterEquiv k M L
      (((characterEquiv k M L).symm χ)⁻¹ * σ • (characterEquiv k M L).symm χ) (b i).toMul := by
    rw [map_mul, mul_apply, map_inv, inv_apply, characterEquiv_smul_apply,
      MulEquiv.apply_symm_apply, hχ, ← hx i σ, div_eq_inv_mul]
  exact h

end Cohomology

end GaloisPoints

universe u

/-- **Hilbert 90 for split tori of finite rank.** For a Galois extension `L/k`, finite or infinite,
and a split torus `T` over `k`, `H¹(Gal(L/k), T(L))` is trivial. -/
theorem splitTorusCommHopfAlgProperty.subsingleton_nonabelianH1 {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : splitTorusCommHopfAlgProperty k H)
    (L : Type*) [Field L] [Algebra k L] [IsGalois k L] :
    Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H.obj L)) := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff k H).mp hH
  let e : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) ≃ₐc[k] H.obj :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i)
  let e' : (ULift.{u} (Fin n) →₀ ℤ) ≃ₗ[ℤ] Additive (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :=
    (AddEquiv.additiveMultiplicative _).symm.toIntLinearEquiv
  have := Module.Free.of_equiv e'
  exact GaloisPoints.subsingleton_nonabelianH1_of_bialgEquiv e.symm

end TauCeti
