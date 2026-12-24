/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Hom
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.PermutationModule
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.RestrictScalars
-- Non-public: flat base change of kernels (`LinearMap.tensorKerEquiv`) is used only to construct
-- the intertwiner comparison `Representation.intertwiningMapBaseChangeEquiv`.
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.GroupTheory.GroupAction.Closure
-- Non-public: flat extension of vectors cut out by finitely many linear maps
-- (`TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero`) is used only in the proof
-- of `Representation.mem_range_lTensor_subtype_of_finite`.
import TauCeti.LinearAlgebra.TensorProduct.Kernel
-- Non-public: the splitting of a module over a finite product of rings
-- (`TensorProduct.equivPiOfBijective`) is used only in the proof of
-- `Representation.nonempty_equiv_of_forall_nonempty_equiv_baseChange`. Through this import, base
-- change of finite products (`TensorProduct.piRight`) is used only to construct
-- `Representation.intertwiningMapBaseChangeEquiv`.
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
-- Non-public: bijectivity of the base-changed quotient map (`QuotSMulTop.baseChange_mkQ_bijective`)
-- is used only to construct `Representation.baseChangeQuotSMulTopEquiv`.
import TauCeti.LinearAlgebra.TensorProduct.Quotient
-- Non-public: the torsion criterion `TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder` is used only
-- in the proof of `Representation.one_tmul_mem_invariants_baseChange_iff`.
import TauCeti.LinearAlgebra.TensorProduct.Torsion
-- Non-public: the `FGModuleCat`-level projection lemmas `FGModuleCat.hom_hom_ofHom` and
-- `FGModuleCat.hom_hom_add` are used only inside the proofs of the `FDRep` base-change API.
import TauCeti.Algebra.Category.FGModuleCat.Basic
-- Non-public: the bundling lemmas `FDRep.character_of` and `FDRep.character_ρ`, the projection
-- lemmas `FDRep.hom_hom_hom_comm`, `FDRep.tensorUnit_ρ` and `FDRep.tensor_ρ`, and the isomorphism
-- constructor `LinearEquiv.toFDRepIso` are used only inside proofs and definition bodies.
import TauCeti.RepresentationTheory.FDRep.Basic
-- Non-public: `LinearMap.IsProj.baseChangeEquiv` is used only in the proof of
-- `Representation.invariantsBaseChangeMap_bijective_of_isProj`.
import TauCeti.LinearAlgebra.Projection.BaseChange

/-!
# Base change of representations

This file extends a representation's scalars to a possibly noncommutative algebra by base-changing
each linear endomorphism. A nonzero common fixed vector after scalar extension to an algebra free
over the base semiring descends to a nonzero common fixed vector over that semiring. Freeness is
inferred automatically for ring algebras over a field. For a semiring algebra `A` over a field `K`,
first install `let : AddCommGroup A := Module.addCommMonoidToAddCommGroup K`.

Two invariants survive the extension unchanged. The **character** is the trace of a linear map, and
the trace of a base-changed endomorphism is the image of the trace
(`LinearMap.trace_baseChange`), so the character of `L ⊗[K] V` is the character of `V` read in `L`.
The **intertwiner space** between two representations of a finite monoid commutes with flat scalar
extension of commutative rings when the source is finite free. An intertwiner is a linear map killed
by the finite family of conditions `σ g ∘ₗ f = f ∘ₗ ρ g`, so its space is a kernel, and flat
extension commutes with that kernel (`LinearMap.tensorKerEquiv`). The version for any monoid and a
free coefficient algebra, and the resulting invariance of intertwiner dimensions over a field, are
in `TauCeti.RepresentationTheory.BaseChange.Intertwiner`.

For a group finitely generated as a monoid, the invariant submodule commutes with flat scalar
extension of commutative rings. Invariants are the kernel of the finite family of maps
`ρ(g) - 1` indexed by a generating set. Flatness preserves that kernel, and the finite product
comparison identifies the base-changed family with the invariance conditions after scalar extension.
For an arbitrary group the natural comparison map `A ⊗_R V^G → (A ⊗_R V)^G` is still injective
when `A` is flat over `R`, since it is the scalar extension of the inclusion `V^G → V`.

**Permutation representations are preserved outright.** A `G`-set `X` gives the free module
`R[X]` with `G` permuting its basis, and extending the scalars along `R → A` gives `A[X]` with the
same permutation: both sides are free on the basis `X`, and the identification matches the basis
vectors, which the two actions permute in the same way. The permutation module also occurs in the
unbundled form `X →₀ R` with the `DistribMulAction` that pushes the support forward
(`Finsupp.comapDistribMulAction`); that form is the same representation read on coefficients
(`TauCeti.ofDistribMulActionComapEquiv`, in `TauCeti.RepresentationTheory.PermutationModule`), so
its scalar extension is a permutation representation too. Over `R = ℤ` this says that the reduction
of a permutation lattice `ℤ[X]` modulo a prime is `k[X]` and its rationalization is `ℚ[X]`.

Scalar extension is also an additive functor on finitely generated representations over commutative
rings, with comparison isomorphisms for tensor units and tensor products. These constructions apply
to torsion modules and do not require the coefficient algebra to be flat.

The comparison for tensor products is the equivalence of unbundled representations
`TauCeti.baseChangeTprodEquiv`, from which the bundled comparisons are built. Scalar extension
keeps an intertwining map surjective, and keeps a pair `φ, ψ` exact when `ψ` is surjective, for
every coefficient algebra. If moreover `φ` is injective, then `A ⊗ φ` is injective as soon as the
target of `ψ` is flat; there the flatness is asked of the module, not of the algebra.

## Main declarations

* `Representation.baseChange`: scalar extension of a representation.
* `Representation.ker_baseChange`: scalar extension to a faithful algebra keeps the kernel of a
  representation on a flat module.
* `Representation.asAlgebraHom_baseChange_mapAlgHom`: an element of `R[G]`, with its coefficients
  mapped to `A`, acts on `A ⊗_R V` as the base change of its action on `V`, with
  `Representation.asAlgebraHom_baseChange_mapRingHom` the same for `MonoidAlgebra.mapRingHom`.
* `Representation.Equiv.asAlgebraHom_ne_zero_of_baseChange`: an element of `R[G]` acting
  nontrivially on a representation equivalent to `A ⊗_R V` acts nontrivially on `V`.
* `Representation.mem_range_lTensor_subtype_of_finite`: if the vectors of a submodule `Q` fixed by
  a finite set `T` lie in `P`, then so do those of `A ⊗ Q` in `A ⊗ P`, for flat `A`. Its corollary
  `Representation.invariantsBaseChangeMap_bijective_of_finite` says that flat scalar extension
  commutes with invariants cut out by finitely many elements.
* `Representation.invariantsBaseChangeEquiv`: flat scalar extension of commutative rings
  commutes with taking the invariants of a group finitely generated as a monoid.
* `Representation.invariantsBaseChangeMap`: the comparison map `A ⊗_R V^G → (A ⊗_R V)^G`
  for commutative rings, injective for flat `A`
  (`Representation.invariantsBaseChangeMap_injective`), and bijective for every `A` when a
  projection onto the invariants extends to one onto the invariants of `A ⊗_R V`
  (`Representation.invariantsBaseChangeMap_bijective_of_isProj`).
* `Representation.averageMap_baseChange`: the averaging projection commutes with scalar
  extension.
* `Representation.one_tmul_mem_invariants_baseChange_iff`: over a field of characteristic zero,
  `1 ⊗ v` is invariant under the base change of a `ℤ`-representation exactly when `v` is fixed up
  to torsion.
* `Representation.equivFinsuppOfBasisLeft_apply_fixed_of_baseChange`: the coordinates of a fixed
  vector of a free scalar extension are fixed.
* `Representation.exists_common_fixed_vector_of_baseChange`: descent of a nonzero common
  fixed vector.
* `Representation.character_baseChange`: the character of a base-changed representation is the
  image of the character.
* `Representation.character_baseChange_eq_algebraMap_trace`: the same for a finite free module over
  a commutative ring.
* `FDRep.character_baseChange`: the same for the scalar extension of an object of `FDRep`.
* `TauCeti.ClassFunction.ofFDRep_baseChange`: the same as class functions, the coefficients changed
  along `algebraMap K L`.
* `Representation.intertwiningDefectAt_baseChange` and
  `Representation.intertwiningDefectAt_homBaseChangeEquiv`: the intertwining defect
  `Representation.intertwiningDefectAt` commutes with scalar extension.
* `Representation.intertwiningMapBaseChangeEquiv`: flat scalar extension of commutative rings
  commutes with intertwiner spaces for finite monoids and finite free source modules.
* `Representation.baseChangeLinHomEquiv`: for a finite projective source, scalar extension of the
  representation `linHom ρ σ` on `Hom(V, W)` is `linHom` of the scalar extensions.
* `Representation.IntertwiningMap.baseChange`: base change transports an intertwining map.
* `Representation.IntertwiningMap.baseChange_surjective`,
  `Representation.IntertwiningMap.baseChange_exact`: base change is right exact on intertwining
  maps.
* `Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange`: the module map of a
  base-changed intertwining map `f` is `A ⊗ f`.
* `Representation.IntertwiningMap.baseChange_surjective`,
  `Representation.IntertwiningMap.baseChange_exact_of_exact` and
  `Representation.IntertwiningMap.baseChange_injective_of_exact`: base change preserves
  surjectivity, exactness of a pair with surjective second map, and injectivity of the first map
  of such a pair when the target of the second is flat.
* `Representation.Equiv.baseChange`: base change transports an equivalence of representations.
* `Representation.baseChangeSelfEquiv`: extension of scalars to the coefficient ring itself is
  equivalent to the original representation.
* `Representation.baseChangeTrivialEquiv`: the base change to `A` of the trivial representation on
  `R` is the trivial representation on `A`.
* `Representation.baseChangeTowerEquiv`: extension of scalars along a tower `R → A → B` in two
  stages is equivalent to extension to `B` at once.
* `Representation.nonempty_equiv_of_forall_nonempty_equiv_baseChange`: over a finite product of
  rings, two representations whose extensions of scalars to every factor are equivalent are
  equivalent.
* `LinearMap.isIntertwiningMap_liftBaseChange_iff`: the `A`-linear extension of an `R`-linear map
  intertwines the base-changed representation exactly when the map intertwines on `V`.
* `Representation.baseChangeQuotSMulTopEquiv`: if `r` maps to `0` in `A`, the base change of `ρ`
  is the base change of its reduction `ρ.quotSMulTop r` modulo `r`.
* `TauCeti.baseChangeOfMulActionEquiv`: the base change of `R[X]` is `A[X]`.
* `TauCeti.baseChangeOfMulActionEquiv_one_tmul`: on `1 ⊗ x` the identification
  `A ⊗_R R[G] ≅ A[G]` extends the coefficients of `x` to `A`.
* `TauCeti.coeff_baseChangeOfMulActionEquiv_one_tmul`: the identification `A ⊗_R R[X] ≅ A[X]`
  maps `1 ⊗ v` to `v` with its coefficients mapped to `A`.
* `TauCeti.baseChangeComapEquiv`: the base change of the permutation module `X →₀ R` is `A[X]`.
* `Representation.baseChangeRestrictScalarsIntEquiv`: a `ZMod n`-representation is its own
  reduction, `ZMod n ⊗_ℤ ρ.restrictScalars ℤ ≅ ρ`.
* `TauCeti.baseChangeTprodEquiv`: the base change of a tensor product of representations is the
  tensor product of the base changes.
* `TauCeti.baseChangeFDRepHom` and `TauCeti.baseChangeFDRep`: scalar extension of an equivariant
  map, and scalar extension as an additive functor `FDRep k G ⥤ FDRep k' G`.
* `TauCeti.baseChangeFDRepUnitIso` and `TauCeti.baseChangeFDRepTensorIso`: the comparison
  isomorphisms `k' ⊗[k] k ≅ k'` and `k' ⊗[k] (V ⊗ W) ≅ (k' ⊗[k] V) ⊗ (k' ⊗[k] W)`, which make the
  functor compatible with the monoidal structures.
-/

public section

section RepresentationBaseChange

open TensorProduct

universe u v w x y

namespace Representation

noncomputable section

variable {G : Type w} {V : Type x} [Monoid G]

section BaseChange

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

/-- Extend the scalars of a representation by base-changing each linear endomorphism. -/
def baseChange (A : Type v) [Semiring A] [Algebra R A]
    (ρ : Representation R G V) : Representation A G (A ⊗[R] V) :=
  ((Module.End.baseChangeHom R A V :
      Module.End R V →ₐ[R] Module.End A (A ⊗[R] V)) :
    Module.End R V →* Module.End A (A ⊗[R] V)).comp ρ

/-- The action of a base-changed representation is the base change of the original action. -/
@[simp]
theorem baseChange_apply (ρ : Representation R G V) (g : G) :
    baseChange A ρ g = (ρ g).baseChange A := by
  rw [baseChange, MonoidHom.comp_apply]
  rfl


/-- Scalar extension commutes with precomposition of a representation. -/
@[simp]
theorem baseChange_comp {H : Type*} [Monoid H]
    (ρ : Representation R G V) (φ : H →* G) :
    baseChange A (ρ.comp φ) = (baseChange A ρ).comp φ := by
  simp only [baseChange, MonoidHom.comp_assoc]

/-- Extension of scalars can only enlarge the kernel. -/
theorem ker_le_ker_baseChange {G : Type*} [Group G] (A : Type v) [Semiring A] [Algebra R A]
    (ρ : Representation R G V) : ρ.ker ≤ (baseChange A ρ).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker] at hg ⊢
  simp [baseChange_apply, hg, Module.End.one_eq_id]

/-- Extension of scalars to a faithful algebra does not change the kernel of a representation on a
flat module, since `v ↦ 1 ⊗ v` is then injective. -/
@[simp]
theorem ker_baseChange {G : Type*} [Group G] (A : Type v) [Semiring A] [Algebra R A]
    [FaithfulSMul R A] [Module.Flat R V] (ρ : Representation R G V) :
    (baseChange A ρ).ker = ρ.ker := by
  refine le_antisymm (fun g hg ↦ ?_) (ker_le_ker_baseChange A ρ)
  rw [MonoidHom.mem_ker, baseChange_apply] at hg
  rw [MonoidHom.mem_ker]
  ext v
  exact Module.Flat.tensorProduct_mk_injective R V A
    (by simpa using LinearMap.congr_fun hg (1 ⊗ₜ v))

/-- **Extension of scalars to the coefficient ring itself is trivial**: `R ⊗[R] V ≃ V`,
`r ⊗ v ↦ r • v` (Mathlib's `TensorProduct.lid`), is an equivalence of representations. -/
def baseChangeSelfEquiv (ρ : Representation R G V) : (baseChange R ρ).Equiv ρ :=
  .mk (_root_.TensorProduct.lid R V) fun g ↦ by ext; simp

/-- The identification `R ⊗[R] V ≃ V` is the scalar multiplication on pure tensors. -/
@[simp]
theorem baseChangeSelfEquiv_tmul (ρ : Representation R G V) (r : R) (v : V) :
    ρ.baseChangeSelfEquiv (r ⊗ₜ v) = r • v :=
  _root_.TensorProduct.lid_tmul v r

/-- The inverse of the identification `R ⊗[R] V ≃ V` sends `v` to `1 ⊗ v`. -/
@[simp]
theorem baseChangeSelfEquiv_symm_apply (ρ : Representation R G V) (v : V) :
    ρ.baseChangeSelfEquiv.symm v = 1 ⊗ₜ v :=
  _root_.TensorProduct.lid_symm_apply v

variable (G R A) in
/-- **The base change of the trivial representation on `R` is the trivial representation on `A`**:
`A ⊗[R] R ≃ A`, `a ⊗ r ↦ r • a` (Mathlib's `TensorProduct.AlgebraTensorModule.rid`), is an
equivalence of representations. -/
def baseChangeTrivialEquiv : (baseChange A (trivial R G R)).Equiv (trivial A G A) :=
  .mk (TensorProduct.AlgebraTensorModule.rid R A A) fun g ↦ by ext; simp

/-- The identification `A ⊗[R] R ≃ A` is the scalar multiplication on pure tensors. -/
@[simp]
theorem baseChangeTrivialEquiv_tmul (a : A) (r : R) :
    baseChangeTrivialEquiv G R A (a ⊗ₜ r) = r • a :=
  TensorProduct.AlgebraTensorModule.rid_tmul A r a

/-- The inverse of the identification `A ⊗[R] R ≃ A` sends `a` to `a ⊗ 1`. -/
@[simp]
theorem baseChangeTrivialEquiv_symm_apply (a : A) :
    (baseChangeTrivialEquiv G R A).symm a = a ⊗ₜ 1 :=
  TensorProduct.AlgebraTensorModule.rid_symm_apply R A a

end BaseChange

section BaseChangeProd

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable {W : Type x} [AddCommMonoid W] [Module R W] {X : Type y} [AddCommMonoid X] [Module R X]

/-- The base change of a product representation is the product of the base changes, as
representations: the underlying linear equivalence is `TensorProduct.prodRight`. -/
noncomputable def baseChangeProdEquiv
    (ρ : Representation R G W) (σ : Representation R G X) :
    Representation.Equiv ((ρ.prod σ).baseChange A)
      ((ρ.baseChange A).prod (σ.baseChange A)) where
  toLinearEquiv := TensorProduct.prodRight R A A W X
  isIntertwining' g := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      simp [TensorProduct.prodRight_tmul, Representation.baseChange_apply,
        LinearMap.baseChange_tmul]
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]

/-- The base change of a product representation sends a pure tensor `a ⊗ (w, x)` to the pair
of pure tensors `(a ⊗ w, a ⊗ x)`. -/
@[simp]
theorem baseChangeProdEquiv_tmul (ρ : Representation R G W) (σ : Representation R G X)
    (a : A) (w : W) (x : X) :
    baseChangeProdEquiv ρ σ (a ⊗ₜ[R] (w, x)) = (a ⊗ₜ[R] w, a ⊗ₜ[R] x) :=
  TensorProduct.prodRight_tmul R A A W X a (w, x)

end BaseChangeProd

section BaseChangeTower

variable {R : Type u} {A : Type v} {B : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [AddCommMonoid V] [Module R V]

/-- **Extension of scalars in stages.** For a tower `R → A → B`, extending the scalars of `ρ` to
`A` and then to `B` is equivalent to extending them to `B` at once: the underlying linear
equivalence `B ⊗[A] (A ⊗[R] V) ≃ B ⊗[R] V` is Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
def baseChangeTowerEquiv (ρ : Representation R G V) :
    (baseChange B (baseChange A ρ)).Equiv (baseChange B ρ) :=
  .mk (AlgebraTensorModule.cancelBaseChange R A B B V) fun g ↦ by
    ext
    simp

/-- The underlying map of `Representation.baseChangeTowerEquiv` is Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
theorem baseChangeTowerEquiv_apply (ρ : Representation R G V) (x : B ⊗[A] (A ⊗[R] V)) :
    baseChangeTowerEquiv ρ x = AlgebraTensorModule.cancelBaseChange R A B B V x :=
  (rfl)

/-- The equivalence `B ⊗[A] (A ⊗[R] V) ≃ B ⊗[R] V` moves the scalar `a` into the first factor. -/
@[simp]
theorem baseChangeTowerEquiv_tmul (ρ : Representation R G V) (b : B) (a : A) (v : V) :
    baseChangeTowerEquiv ρ (b ⊗ₜ[A] (a ⊗ₜ[R] v)) = (a • b) ⊗ₜ[R] v :=
  AlgebraTensorModule.cancelBaseChange_tmul R A B b v a

/-- The inverse of `B ⊗[A] (A ⊗[R] V) ≃ B ⊗[R] V` sends `b ⊗ v` to `b ⊗ (1 ⊗ v)`. -/
@[simp]
theorem baseChangeTowerEquiv_symm_tmul (ρ : Representation R G V) (b : B) (v : V) :
    (baseChangeTowerEquiv (A := A) ρ).symm (b ⊗ₜ[R] v) = b ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul R A B b v

end BaseChangeTower

section BaseChangePi

variable {R : Type u} {ι : Type*} {A : ι → Type*} [CommSemiring R] [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] {W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

/-- **Equivalence over a finite product of rings is checked on the factors.** If `R → ∀ i, A i` is
an isomorphism onto a finite product, and the extensions of scalars of `ρ` and `σ` to every factor
`A i` are equivalent, then `ρ` and `σ` are equivalent. -/
theorem nonempty_equiv_of_forall_nonempty_equiv_baseChange [Finite ι]
    (hR : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (A i)))
    (h : ∀ i, Nonempty ((baseChange (A i) ρ).Equiv (baseChange (A i) σ))) :
    Nonempty (ρ.Equiv σ) := by
  obtain ⟨φ⟩ : Nonempty (∀ i, (baseChange (A i) ρ).Equiv (baseChange (A i) σ)) :=
    ⟨fun i ↦ (h i).some⟩
  have hb : Function.Bijective fun (r : R) i ↦ r • (1 : A i) := by
    convert hR using 2 with r
    ext i
    simp [Algebra.smul_def]
  let eV := TensorProduct.equivPiOfBijective V (fun i ↦ (1 : A i)) hb
  let eW := TensorProduct.equivPiOfBijective W (fun i ↦ (1 : A i)) hb
  let ψ : V ≃ₗ[R] W := eV ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ (φ i).toLinearEquiv.restrictScalars R) ≪≫ₗ eW.symm
  -- The `i`th component of `ψ v` is `φ i (1 ⊗ v)`, and `φ i` intertwines the base changes.
  have hψ (v : V) (i : ι) : eW (ψ v) i = φ i (1 ⊗ₜ v) := by simp [ψ, eV]
  refine ⟨.mk ψ fun g ↦ LinearMap.ext fun v ↦ eW.injective <| funext fun i ↦ ?_⟩
  have hφ := IntertwiningMap.isIntertwining _ _ (φ i).toIntertwiningMap g (1 ⊗ₜ v)
  simp only [baseChange_apply, LinearMap.baseChange_tmul, Equiv.coe_toIntertwiningMap] at hφ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ, hφ, ← hψ]
  simp [eW]

end BaseChangePi

section AsAlgebraHom

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

/-- An element of `R[G]`, read in `A[G]` by mapping its coefficients to `A`, acts on the base
change of `ρ` as the base change of its action on `V`. -/
@[simp]
theorem asAlgebraHom_baseChange_mapAlgHom (ρ : Representation R G V) (a : MonoidAlgebra R G) :
    (baseChange A ρ).asAlgebraHom (MonoidAlgebra.mapAlgHom G (Algebra.ofId R A) a) =
      (ρ.asAlgebraHom a).baseChange A := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.baseChange_add]
  | single g c => simp [asAlgebraHom_single, LinearMap.baseChange_smul, algebraMap_smul]

/-- An element of `R[G]`, read in `A[G]` through `MonoidAlgebra.mapRingHom`, acts on the base
change of `ρ` as the base change of its action on `V`. -/
@[simp]
theorem asAlgebraHom_baseChange_mapRingHom (ρ : Representation R G V) (a : MonoidAlgebra R G) :
    (baseChange A ρ).asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R A) a) =
      (ρ.asAlgebraHom a).baseChange A := by
  rw [← MonoidAlgebra.mapAlgHom_ofId_apply, asAlgebraHom_baseChange_mapAlgHom]

/-- An element of `R[G]` which acts nontrivially on a representation `σ` over `A` also acts
nontrivially on every representation over `R` whose base change is equivalent to `σ`. -/
theorem Equiv.asAlgebraHom_ne_zero_of_baseChange {W : Type*} [AddCommMonoid W] [Module A W]
    {ρ : Representation R G V} {σ : Representation A G W} (E : (ρ.baseChange A).Equiv σ)
    {x : MonoidAlgebra R G}
    (h : σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R A) x) ≠ 0) :
    ρ.asAlgebraHom x ≠ 0 := by
  refine fun h0 ↦ h (LinearMap.ext fun v ↦ ?_)
  have h1 : (ρ.baseChange A).asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R A) x) = 0 := by
    rw [asAlgebraHom_baseChange_mapRingHom, h0, LinearMap.baseChange_zero]
  have h2 := E.apply_asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R A) x) (E.symm v)
  rw [h1, LinearMap.zero_apply, map_zero] at h2
  simpa using h2.symm

/-- The action of a basis element of the monoid algebra on a pure tensor in a base-changed
representation: `single g b` sends `c ⊗ v` to `(b * c) ⊗ (ρ g v)`. -/
theorem asAlgebraHom_baseChange_single_tmul (ρ : Representation R G V) (g : G) (b c : A)
    (v : V) :
    (ρ.baseChange A).asAlgebraHom (MonoidAlgebra.single g b) (c ⊗ₜ[R] v) =
      (b * c) ⊗ₜ[R] (ρ g v) := by
  rw [asAlgebraHom_single, baseChange_apply, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

end AsAlgebraHom

/-- A vector fixed by the elements of a monoid generating set is fixed by the whole monoid. -/
private theorem fixed_iff_of_closure_eq_top {k : Type*} [Semiring k] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) {T : Set G}
    (hT : Submonoid.closure T = ⊤) (v : V) :
    (∀ g : T, ρ g v = v) ↔ ∀ g, ρ g v = v := by
  let _ : MulAction G V := MulAction.compHom V ρ
  have h := TauCeti.Submonoid.forall_smul_eq_self_iff_of_closure_eq_top hT (x := v)
  exact ⟨fun hv ↦ h.mpr (fun g hg ↦ hv ⟨g, hg⟩), fun hv g ↦ hv g⟩

section FixedVectors

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable [AddCommGroup V] [Module R V]

/-- **Vectors fixed by finitely many elements, after flat scalar extension.** Suppose that a vector
of the submodule `Q` lies in `P` as soon as it is fixed by the elements of a finite set `T`. Then
the same holds after a flat scalar extension to a possibly noncommutative algebra: a vector in the
range of `A ⊗ Q` that is fixed by the elements of `T` lies in the range of `A ⊗ P`. -/
theorem mem_range_lTensor_subtype_of_finite [Module.Flat R A] (ρ : Representation R G V)
    {T : Set G} (hT : T.Finite) {P Q : Submodule R V}
    (hP : ∀ v ∈ Q, (∀ t ∈ T, ρ t v = v) → v ∈ P) {x : A ⊗[R] V}
    (hxQ : x ∈ LinearMap.range (Q.subtype.lTensor A)) (hx : ∀ t ∈ T, baseChange A ρ t x = x) :
    x ∈ LinearMap.range (P.subtype.lTensor A) := by
  have : Finite T := hT
  refine TensorProduct.mem_range_lTensor_subtype_of_forall_lTensor_eq_zero
    (fun t : T ↦ ρ t - LinearMap.id)
    (fun v hv h ↦ hP v hv fun t ht ↦ by simpa [sub_eq_zero] using h ⟨t, ht⟩) hxQ fun t ↦ ?_
  have ht := hx t t.property
  rw [baseChange_apply, LinearMap.baseChange_eq_lTensor] at ht
  rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply, ht,
    sub_self]

/-- If membership in a submodule is characterized by fixedness under a finitely generated monoid
action, then after flat scalar extension to a possibly noncommutative algebra, the range of the
tensored inclusion is exactly the submodule of fixed vectors. -/
theorem mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg [Module.Flat R A] [Monoid.FG G]
    (ρ : Representation R G V) (P : Submodule R V)
    (hP : ∀ v, v ∈ P ↔ ∀ g, ρ g v = v) {x : A ⊗[R] V} :
    x ∈ LinearMap.range (P.subtype.lTensor A) ↔ ∀ g, baseChange A ρ g x = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩ g
    have h : ρ g ∘ₗ P.subtype = P.subtype := LinearMap.ext fun v ↦ (hP v).1 v.property g
    rw [baseChange_apply, LinearMap.baseChange_eq_lTensor, ← LinearMap.lTensor_comp_apply, h]
  · obtain ⟨T, hT, hfinite⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
    exact ρ.mem_range_lTensor_subtype_of_finite (Q := ⊤) hfinite
      (fun v _ hv ↦ (hP v).2 ((ρ.fixed_iff_of_closure_eq_top hT v).1 fun g ↦ hv g g.property))
      (LinearMap.lTensor_surjective A (LinearMap.range_eq_top.1 (Submodule.range_subtype ⊤)) x)
      fun t _ ↦ hx t

end FixedVectors

section Invariants

variable {G : Type w} [Group G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module.Flat R A]

omit [Module.Flat R A] in
/-- The natural comparison map `A ⊗_R V^G → (A ⊗_R V)^G`, the base change of the inclusion of the
invariants. Applied to the restriction of `ρ` to a subgroup `U`, it is `A ⊗_R V^U → (A ⊗_R V)^U`
(`Representation.baseChange_comp`). No flatness and no finiteness of `G` is needed to define it. -/
noncomputable def invariantsBaseChangeMap (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants →ₗ[A] (baseChange A ρ).invariants :=
  (AlgebraTensorModule.lTensor A A ρ.invariants.subtype).codRestrict _ fun x ↦ by
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a v =>
      exact (mem_invariants _ _).2 fun g ↦ by
        simp [mem_invariants _ _ |>.1 v.property g]

omit [Module.Flat R A] in
/-- The comparison map is the scalar extension of the inclusion of the invariant submodule. -/
@[simp]
theorem coe_invariantsBaseChangeMap (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeMap x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x :=
  (rfl)

omit [Module.Flat R A] in
theorem coe_invariantsBaseChangeMap_tmul (ρ : Representation R G V) (a : A) (v : ρ.invariants) :
    (ρ.invariantsBaseChangeMap (a ⊗ₜ[R] v) : A ⊗[R] V) = a ⊗ₜ[R] (v : V) :=
  (rfl)

omit [Module.Flat R A] in
/-- **Invariants commute with a scalar extension along which a projection onto them extends.** If
`P` is a projection of `V` onto `V^G` whose scalar extension is a projection of `A ⊗_R V` onto
`(A ⊗_R V)^G`, then the comparison map `A ⊗_R V^G → (A ⊗_R V)^G` is bijective, flat or not. -/
theorem invariantsBaseChangeMap_bijective_of_isProj (ρ : Representation R G V) {P : V →ₗ[R] V}
    (hP : LinearMap.IsProj ρ.invariants P)
    (hA : LinearMap.IsProj (baseChange A ρ).invariants (P.baseChange A)) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  have hmap : ⇑(ρ.invariantsBaseChangeMap (A := A)) = hP.baseChangeEquiv hA :=
    funext fun x ↦ Subtype.ext <| by
      rw [coe_invariantsBaseChangeMap, LinearMap.IsProj.coe_baseChangeEquiv_apply,
        LinearMap.baseChange_eq_lTensor]
  rw [hmap]
  exact LinearEquiv.bijective _

/-- **The comparison map is injective for flat coefficients.** -/
theorem invariantsBaseChangeMap_injective (ρ : Representation R G V) :
    Function.Injective (ρ.invariantsBaseChangeMap (A := A)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [coe_invariantsBaseChangeMap, coe_invariantsBaseChangeMap] at h'
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) ρ.invariants.subtype
    ρ.invariants.injective_subtype h'

/-- **Flat scalar extension commutes with invariants cut out by finitely many elements.** If the
vectors fixed by the elements of a finite set `T` are invariant, the invariant comparison map is
bijective for flat coefficients. -/
theorem invariantsBaseChangeMap_bijective_of_finite (ρ : Representation R G V) {T : Set G}
    (hT : T.Finite) (h : ∀ v, (∀ t ∈ T, ρ t v = v) → v ∈ ρ.invariants) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  refine ⟨ρ.invariantsBaseChangeMap_injective, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := ρ.mem_range_lTensor_subtype_of_finite (Q := ⊤) hT (fun v _ ↦ h v)
    (LinearMap.lTensor_surjective A (LinearMap.range_eq_top.1 (Submodule.range_subtype ⊤)) y.val)
    fun t _ ↦ (mem_invariants _ _).1 y.property t
  exact ⟨x, Subtype.ext ((ρ.coe_invariantsBaseChangeMap x).trans hx)⟩

/-- For a group finitely generated as a monoid and a flat extension of commutative rings,
the invariant comparison map is bijective. -/
theorem invariantsBaseChangeMap_bijective [Monoid.FG G] (ρ : Representation R G V) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  obtain ⟨T, hT, hfinite⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  exact ρ.invariantsBaseChangeMap_bijective_of_finite hfinite fun v hv ↦
    (mem_invariants _ _).2 ((ρ.fixed_iff_of_closure_eq_top hT v).1 fun g ↦ hv g g.property)

/-- For a flat extension of commutative rings `R → A` and a group `G` finitely generated as a
monoid, the canonical comparison identifies the scalar extension of the invariant submodule
of `ρ` with the invariants of the scalar-extended representation. -/
noncomputable def invariantsBaseChangeEquiv [Monoid.FG G] (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ ρ.invariantsBaseChangeMap_bijective

/-- The flat base-change equivalence of invariants has the canonical comparison as its
linear map. -/
@[simp]
theorem toLinearMap_invariantsBaseChangeEquiv [Monoid.FG G] (ρ : Representation R G V) :
    (ρ.invariantsBaseChangeEquiv (A := A)).toLinearMap = ρ.invariantsBaseChangeMap :=
  LinearMap.ext (LinearEquiv.ofBijective_apply _)

/-- The base-change equivalence is the canonical scalar extension of the inclusion of the
invariant submodule into the ambient representation. -/
@[simp]
theorem coe_invariantsBaseChangeEquiv [Monoid.FG G]
    (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    ((ρ.invariantsBaseChangeEquiv (A := A) x :
        (baseChange A ρ).invariants) : A ⊗[R] V) =
      ρ.invariants.subtype.lTensor A x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquiv,
    coe_invariantsBaseChangeMap]

end Invariants

section Average

variable {G : Type w} [Group G] [Fintype G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [Invertible (Fintype.card G : R)] [Invertible (Fintype.card G : A)]
variable [AddCommGroup V] [Module R V]

/-- **Averaging commutes with scalar extension.** When `#G` is invertible, the averaging
projection of the scalar-extended representation is the scalar extension of the averaging
projection. No flatness of `A` over `R` is needed. -/
theorem averageMap_baseChange (ρ : Representation R G V) :
    (baseChange A ρ).averageMap = ρ.averageMap.baseChange A := by
  -- The inverse of `#G` in `A` is the image of its inverse in `R`.
  have hinv : (⅟(Fintype.card G : A)) = algebraMap R A ⅟(Fintype.card G : R) :=
    invOf_eq_right_inv <| by rw [← map_natCast (algebraMap R A), ← map_mul, mul_invOf_self, map_one]
  simp only [averageMap, GroupAlgebra.average, MonoidAlgebra.of_apply]
  rw [map_smul, map_smul, map_sum, map_sum]
  simp only [asAlgebraHom_single_one, baseChange_apply, LinearMap.baseChange_smul, hinv,
    algebraMap_smul]
  exact congrArg _ (map_sum (LinearMap.baseChangeHom R A V V) _ _).symm

end Average

section Torsion

variable {G : Type w} [Group G] {A : Type v} [Field A] [CharZero A]
variable [AddCommGroup V] [Module ℤ V]

/-- **Vectors fixed up to torsion**: for a representation `ρ` over `ℤ` and a field `A` of
characteristic zero, `1 ⊗ v` is invariant under the scalar extension of `ρ` to `A` exactly when
every `ρ g v - v` has finite additive order, since `1 ⊗ m` vanishes in `A ⊗[ℤ] V` exactly when
`m` is torsion. -/
theorem one_tmul_mem_invariants_baseChange_iff (ρ : Representation ℤ G V) (v : V) :
    (1 : A) ⊗ₜ[ℤ] v ∈ (baseChange A ρ).invariants ↔ ∀ g, IsOfFinAddOrder (ρ g v - v) := by
  simp only [mem_invariants, baseChange_apply, LinearMap.baseChange_tmul,
    ← TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder (A := A), TensorProduct.tmul_sub, sub_eq_zero]

end Torsion

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [Module.Free R A] [AddCommMonoid V] [Module R V]

omit [Module.Free R A] in
/-- If `w ∈ A ⊗[R] V` is fixed by the scalar extension of `ρ`, then so is each coordinate of `w`
in a basis of `A`: writing `w = ∑ bᵢ ⊗ vᵢ`, the group acts on the coefficients `vᵢ`. -/
theorem equivFinsuppOfBasisLeft_apply_fixed_of_baseChange {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι R A) (ρ : Representation R G V) {w : A ⊗[R] V}
    (hfixed : ∀ g, baseChange A ρ g w = w) (i : ι) (g : G) :
    ρ g (TensorProduct.equivFinsuppOfBasisLeft b w i) =
      TensorProduct.equivFinsuppOfBasisLeft b w i := by
  rw [← Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply, ← LinearMap.baseChange_eq_lTensor,
    ← baseChange_apply, hfixed g]

/-- A nonzero common fixed vector after scalar extension to an algebra free over the base
semiring descends to a nonzero common fixed vector over the base semiring. Neither commutativity
nor nontriviality of the coefficient algebra is needed.

Freeness is inferred automatically for ring algebras over a field. For a semiring algebra `A` over
a field `K`, first install
`let : AddCommGroup A := Module.addCommMonoidToAddCommGroup K`. -/
theorem exists_common_fixed_vector_of_baseChange
    (ρ : Representation R G V) {w : A ⊗[R] V} (hw : w ≠ 0)
    (hfixed : ∀ g, baseChange A ρ g w = w) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let b := Module.Free.chooseBasis R A
  let e := TensorProduct.equivFinsuppOfBasisLeft b (N := V)
  have he : e w ≠ 0 := fun h ↦ hw (e.map_eq_zero_iff.mp h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
  simp only [FunLike.coe_zero, Pi.zero_apply] at hi
  exact ⟨e w i, hi, equivFinsuppOfBasisLeft_apply_fixed_of_baseChange b ρ hfixed i⟩

end

end Representation

section Character

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]
variable {V : Type*} [AddCommGroup V] [Module K V]

namespace Representation

/-- The character of the base change of a representation on a finite free module over a commutative
ring is the image of the trace. Over a field see `Representation.character_baseChange`, which needs
no finiteness. -/
theorem character_baseChange_eq_algebraMap_trace {R A M G : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [Monoid G]
    (ρ : Representation R G M) (g : G) :
    (baseChange A ρ).character g = algebraMap R A (LinearMap.trace R M (ρ g)) := by
  rw [character, baseChange_apply, LinearMap.trace_baseChange]

/-- **The character is unchanged by base change**, read through the structure map: the character of
`L ⊗[K] V` at `g` is the image in `L` of the character of `V` at `g`, because the trace of a
base-changed endomorphism is the image of its trace. -/
@[simp]
theorem character_baseChange {G : Type*} [Monoid G]
    (ρ : Representation K G V) (g : G) :
    (baseChange L ρ).character g = algebraMap K L (ρ.character g) := by
  by_cases hV : FiniteDimensional K V
  · exact character_baseChange_eq_algebraMap_trace ρ g
  · -- Both traces are `0`: `L ⊗[K] V` is finite-dimensional over `L` only if `V` is over `K`.
    have hL : ¬ FiniteDimensional L (L ⊗[K] V) := fun h => hV (by
      have h' := Module.rank_lt_aleph0_iff.2 h
      rw [Module.rank_baseChange, Cardinal.lift_lt_aleph0] at h'
      exact Module.rank_lt_aleph0_iff.1 h')
    have hK : ¬ ∃ s : Finset V, Nonempty (Module.Basis s K V) :=
      fun ⟨_, ⟨b⟩⟩ => hV (Module.Finite.of_basis b)
    have hL' : ¬ ∃ s : Finset (L ⊗[K] V), Nonempty (Module.Basis s L (L ⊗[K] V)) :=
      fun ⟨_, ⟨b⟩⟩ => hL (Module.Finite.of_basis b)
    simp [character, LinearMap.trace, hK, hL']

end Representation

namespace FDRep

/-- **The character of a scalar extension in `FDRep`** is the character of the original
representation read in the larger field: `χ_{L ⊗[K] V} = algebraMap K L ∘ χ_V`.

Not `@[simp]`: its left-hand side is not in simp normal form, since `simp` already rewrites it
with `FDRep.character_of` and then the pointwise `Representation.character_baseChange`. -/
theorem character_baseChange {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type*} [Monoid G] (V : FDRep K G) :
    (FDRep.of (Representation.baseChange L V.ρ)).character =
      algebraMap K L ∘ V.character := by
  funext g
  rw [FDRep.character_of, Representation.character_baseChange, Function.comp_apply,
    FDRep.character_ρ]

end FDRep

namespace TauCeti.ClassFunction

/-- **The class function of a scalar extension in `FDRep`** is the class function of the original
representation with its coefficients changed along `algebraMap K L`. -/
@[simp]
theorem ofFDRep_baseChange {K L : Type u} [Field K] [Field L]
    [Algebra K L] {G : Type*} [Group G] (V : FDRep K G) :
    ClassFunction.ofFDRep (FDRep.of (Representation.baseChange L V.ρ)) =
      ClassFunction.map (algebraMap K L) (ClassFunction.ofFDRep V) :=
  Subtype.ext (funext fun g => by
    rw [ClassFunction.ofFDRep_apply, ClassFunction.map_apply, ClassFunction.ofFDRep_apply,
      FDRep.character_baseChange, Function.comp_apply])

end TauCeti.ClassFunction

end Character

end RepresentationBaseChange

section BaseChangeConstructions

section Transport

open TensorProduct

variable {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
  {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

namespace Representation.IntertwiningMap

/-- **Base change transports an intertwining map**: `A ⊗ f : A ⊗[R] V → A ⊗[R] W` intertwines the
base-changed representations, because the extension acts on the second factor, where `f` already
intertwines the two actions. -/
def baseChange (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    IntertwiningMap (Representation.baseChange A ρ) (Representation.baseChange A σ) where
  toLinearMap := f.toLinearMap.baseChange A
  isIntertwining' g := by
    ext a
    simp [f.isIntertwining]

/-- A base-changed intertwining map acts on the second factor of a pure tensor. -/
@[simp]
theorem baseChange_tmul (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A]
    (a : A) (v : V) : f.baseChange A (a ⊗ₜ[R] v) = a ⊗ₜ[R] f v :=
  (rfl)

/-- The linear map underlying a base-changed intertwining map is the base change of the
underlying linear map. -/
@[simp]
theorem toLinearMap_baseChange
    (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    (f.baseChange A).toLinearMap = f.toLinearMap.baseChange A :=
  (rfl)

/-- A base-changed intertwining map has the same underlying function as the base change of the
underlying linear map. Not `@[simp]`: it would rewrite the left-hand side of
`Representation.IntertwiningMap.baseChange_tmul`. -/
theorem coe_baseChange (f : IntertwiningMap ρ σ) (A : Type*) [Semiring A] [Algebra R A] :
    ⇑(f.baseChange A) = f.toLinearMap.baseChange A :=
  (rfl)

/-- The base change of a surjective intertwining map is surjective. -/
theorem baseChange_surjective {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) (A : Type*)
    [Semiring A] [Algebra R A] : Function.Surjective (f.baseChange A) := by
  rw [coe_baseChange]
  exact LinearMap.baseChange_surjective A hf

/-- **Base change is right exact on intertwining maps**: if `V → W → U → 0` is exact, then so is
its base change at `A ⊗ W`. -/
theorem baseChange_exact {R G V W U : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] {ρ : Representation R G V}
    {σ : Representation R G W} {τ : Representation R G U} {f : IntertwiningMap ρ σ}
    {g : IntertwiningMap σ τ} (h : Function.Exact f g) (hg : Function.Surjective g) (A : Type*)
    [Ring A] [Algebra R A] : Function.Exact (f.baseChange A) (g.baseChange A) := by
  simpa only [coe_baseChange, LinearMap.baseChange_eq_lTensor] using lTensor_exact A h hg

/-- The `A[G]`-linear map attached to a base-changed intertwining map `f` is `A ⊗ f` on the
underlying types: `Representation.IntertwiningMap.equivLinearMapAsModule` keeps the
underlying function (`Representation.IntertwiningMap.equivLinearMapAsModule_apply`). -/
theorem coe_equivLinearMapAsModule_baseChange (f : IntertwiningMap ρ σ) (A : Type*)
    [CommSemiring A] [Algebra R A] :
    ⇑(equivLinearMapAsModule _ _ (f.baseChange A)) = f.toLinearMap.lTensor A := by
  funext x
  rw [equivLinearMapAsModule_apply, ← LinearMap.baseChange_eq_lTensor]
  -- `x : asModule` is an element of `A ⊗[R] V`, and `f.baseChange A` is
  -- `f.toLinearMap.baseChange A` (`Representation.IntertwiningMap.toLinearMap_baseChange`).
  rfl

/-- **Base change preserves composition**: the base change of `g ∘ f` is the composite of the base
changes `A ⊗ g ∘ A ⊗ f`. -/
@[simp]
theorem baseChange_comp {U : Type*} [AddCommMonoid U]
    [Module R U] {τ : Representation R G U}
    (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ)
    (A : Type*) [Semiring A] [Algebra R A] :
    (g.comp f).baseChange A = (g.baseChange A).comp (f.baseChange A) :=
  ext (LinearMap.baseChange_comp ..)

/-- **Base change preserves a scalar composite**: if `g ∘ f` is multiplication by `r : R`, then so
is the composite of the base changes `A ⊗ g ∘ A ⊗ f`. -/
theorem baseChange_apply_baseChange_apply_of_comp_eq_smul
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ ρ}
    {r : R} (hgf : ∀ v, g (f v) = r • v) (A : Type*) [Semiring A] [Algebra R A]
    (x : A ⊗[R] V) : g.baseChange A (f.baseChange A x) = r • x := by
  have hcomp : g.toLinearMap ∘ₗ f.toLinearMap = r • LinearMap.id := LinearMap.ext hgf
  have h := congrArg (fun φ ↦ φ.toLinearMap) (baseChange_comp g f A)
  rw [toLinearMap_baseChange, comp_toLinearMap, hcomp,
    LinearMap.baseChange_smul, LinearMap.baseChange_id] at h
  exact (LinearMap.congr_fun h x).symm

/-- An intertwining map with two scalar inverse composites becomes bijective after base
change whenever both scalars become units in the new coefficient semiring. -/
theorem baseChange_bijective_of_comp_eq_smul
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ ρ}
    {r s : R} (hgf : ∀ v, g (f v) = r • v) (hfg : ∀ w, f (g w) = s • w)
    (A : Type*) [Semiring A] [Algebra R A] (hr : IsUnit (algebraMap R A r))
    (hs : IsUnit (algebraMap R A s)) :
    Function.Bijective (f.baseChange A) :=
  LinearMap.baseChange_bijective_of_comp_eq_smul (LinearMap.ext hgf) (LinearMap.ext hfg) A hr hs

/-- **Base change of a surjective intertwining map is surjective**: if `f` is
surjective, then `A ⊗ f` is surjective. This is `LinearMap.lTensor_surjective`
read on the base-changed intertwining map itself. -/
theorem baseChange_surjective {f : IntertwiningMap ρ σ} (hf : Function.Surjective f)
    (A : Type*) [Semiring A] [Algebra R A] : Function.Surjective (f.baseChange A) := by
  rw [coe_baseChange, LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_surjective A hf

end Representation.IntertwiningMap

namespace Representation.Equiv

/-- **Base change transports an equivalence of representations**: an equivariant isomorphism
`ρ ≃ σ` becomes an equivariant isomorphism `A ⊗[R] V ≃ A ⊗[R] W` after extending the scalars,
because the extension acts on the second factor, where the equivalence already intertwines the
two actions. -/
def baseChange (φ : ρ.Equiv σ) (A : Type*) [Semiring A] [Algebra R A] :
    (Representation.baseChange A ρ).Equiv (Representation.baseChange A σ) :=
  .mk (AlgebraTensorModule.congr (LinearEquiv.refl A A) φ.toLinearEquiv) fun g => by
    ext a
    simp [φ.toIntertwiningMap.isIntertwining]

/-- A base-changed equivalence acts on the second factor of a pure tensor. -/
@[simp]
theorem baseChange_tmul (φ : ρ.Equiv σ) (A : Type*) [Semiring A]
    [Algebra R A] (a : A) (v : V) : φ.baseChange A (a ⊗ₜ[R] v) = a ⊗ₜ[R] φ v := by
  simp only [baseChange, mk_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    toLinearEquiv_apply, coe_toIntertwiningMap]

/-- The inverse of a base-changed equivalence acts by the inverse on the second factor of a pure
tensor. -/
@[simp]
theorem baseChange_symm_tmul (φ : ρ.Equiv σ) (A : Type*)
    [Semiring A] [Algebra R A] (a : A) (w : W) :
    (φ.baseChange A).symm (a ⊗ₜ[R] w) = a ⊗ₜ[R] φ.symm w := by
  have h : φ.baseChange A (a ⊗ₜ[R] φ.symm w) = a ⊗ₜ[R] w := by
    rw [baseChange_tmul, apply_symm_apply]
  rw [← h, symm_apply_apply]

end Representation.Equiv

namespace LinearMap

/-- **The `A`-linear extension of an `R`-linear map intertwines exactly when the map does**: for
a representation `σ` on an `A`-module `U`, the extension `A ⊗[R] V → U` of `c : V → U` intertwines
the base change of `ρ` with `σ` if and only if `c (ρ g v) = σ g (c v)` for all `g` and `v`. -/
theorem isIntertwiningMap_liftBaseChange_iff {A : Type*} [CommSemiring A]
    [Algebra R A] {U : Type*} [AddCommMonoid U] [Module R U] [Module A U] [IsScalarTower R A U]
    (ρ : Representation R G V) (σ : Representation A G U) (c : V →ₗ[R] U) :
    (Representation.baseChange A ρ).IsIntertwiningMap σ (c.liftBaseChange A) ↔
      ∀ g v, c (ρ g v) = σ g (c v) := by
  refine ⟨fun h g v ↦ by simpa using h.isIntertwining g (1 ⊗ₜ v), fun h ↦ ⟨fun g x ↦ ?_⟩⟩
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearMap

end Transport

section BaseChangeExact

open TensorProduct

variable {R : Type*} [CommRing R] {G : Type*} [Monoid G] {V₁ V₂ V₃ : Type*}
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid V₃] [Module R V₃]
  {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂} {ρ₃ : Representation R G V₃}
  {φ : Representation.IntertwiningMap ρ₁ ρ₂} {ψ : Representation.IntertwiningMap ρ₂ ρ₃}

namespace Representation.IntertwiningMap

/-- **Base change of an exact pair of intertwining maps is injective on the first
map**: if `φ` is injective, the pair `φ, ψ` is exact, `ψ` is surjective and the
target of `ψ` is flat, then `A ⊗ φ` is injective. This is
`LinearMap.lTensor_injective_of_exact_of_flat` read on the base-changed intertwining
maps themselves. -/
theorem baseChange_injective_of_exact [Module.Flat R V₃]
    (hφ : Function.Injective φ) (hφψ : Function.Exact φ ψ) (hψ : Function.Surjective ψ)
    (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective (φ.baseChange A) := by
  -- Modules over the ring `R` are additive groups, as Mathlib's exactness lemmas ask.
  let := Module.addCommMonoidToAddCommGroup R (M := V₁)
  let := Module.addCommMonoidToAddCommGroup R (M := V₂)
  let := Module.addCommMonoidToAddCommGroup R (M := V₃)
  let := Module.addCommMonoidToAddCommGroup R (M := A)
  rw [coe_baseChange, LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_injective_of_exact_of_flat ψ.toLinearMap hψ φ.toLinearMap hφ hφψ A

/-- **Base change of an exact pair of intertwining maps is exact**: if the pair
`φ, ψ` is exact and `ψ` is surjective, then the pair `A ⊗ φ, A ⊗ ψ` is exact. This
is `lTensor_exact` read on the base-changed intertwining maps themselves. -/
theorem baseChange_exact_of_exact
    (hφψ : Function.Exact φ ψ) (hψ : Function.Surjective ψ)
    (A : Type*) [Semiring A] [Algebra R A] :
    Function.Exact (φ.baseChange A) (ψ.baseChange A) := by
  -- Modules over the ring `R` are additive groups, as Mathlib's exactness lemmas ask.
  let := Module.addCommMonoidToAddCommGroup R (M := V₁)
  let := Module.addCommMonoidToAddCommGroup R (M := V₂)
  let := Module.addCommMonoidToAddCommGroup R (M := V₃)
  let := Module.addCommMonoidToAddCommGroup R (M := A)
  rw [coe_baseChange, coe_baseChange, LinearMap.baseChange_eq_lTensor,
    LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact A (f := φ.toLinearMap) (g := ψ.toLinearMap) hφψ hψ

end Representation.IntertwiningMap

end BaseChangeExact

section QuotSMulTop

variable {R A G V : Type*} [CommRing R] [Ring A] [Algebra R A] [Monoid G] [AddCommGroup V]
  [Module R V]

namespace Representation

/-- **Base change only sees the reduction modulo a vanishing scalar.** If `r : R` maps to `0` in
the `R`-algebra `A`, the base change of the quotient map `V → V ⧸ rV` is an equivalence
`A ⊗[R] V ≃ A ⊗[R] (V ⧸ rV)` between the base changes of `ρ` and of its reduction
`ρ.quotSMulTop r`. For `R = ℤ` and `A` of characteristic `ℓ`, the reduction `A ⊗[ℤ] V` of a
`G`-module is that of `V ⧸ ℓV`. -/
noncomputable def baseChangeQuotSMulTopEquiv
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) :
    (baseChange A ρ).Equiv (baseChange A (ρ.quotSMulTop r)) :=
  Equiv.mk (LinearEquiv.ofBijective _ (QuotSMulTop.baseChange_mkQ_bijective hr)) fun g ↦ by
    ext v
    simp

/-- `Representation.baseChangeQuotSMulTopEquiv` reduces the second factor of a pure tensor. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_tmul (ρ : Representation R G V)
    {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    ρ.baseChangeQuotSMulTopEquiv hr (a ⊗ₜ[R] v) = a ⊗ₜ[R] Submodule.Quotient.mk v :=
  (rfl)

/-- The inverse of `Representation.baseChangeQuotSMulTopEquiv` lifts the second factor of a pure
tensor along the quotient map. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_symm_tmul
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    (ρ.baseChangeQuotSMulTopEquiv hr).symm (a ⊗ₜ[R] Submodule.Quotient.mk v) = a ⊗ₜ[R] v := by
  rw [← baseChangeQuotSMulTopEquiv_tmul ρ hr, Equiv.symm_apply_apply]

end Representation

end QuotSMulTop

section Intertwiner

open TensorProduct

variable {K : Type*} {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
variable {G : Type*} [Monoid G]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

namespace Representation

/-- **The intertwining defect of a base-changed map is the base change of its defect**: the
intertwining defect at `g` of `f.baseChange L` for the base-changed representations is the base
change of the defect of `f`. -/
theorem intertwiningDefectAt_baseChange (ρ : Representation K G V) (σ : Representation K G W)
    (g : G) (f : V →ₗ[K] W) :
    intertwiningDefectAt (baseChange L ρ) (baseChange L σ) g (f.baseChange L)
      = (intertwiningDefectAt ρ σ g f).baseChange L := by
  rw [intertwiningDefectAt_apply, intertwiningDefectAt_apply, LinearMap.baseChange_sub,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, baseChange_apply, baseChange_apply]

/-- The **intertwining defect** of a linear map `f : V →ₗ[K] W`: the family
`g ↦ σ g ∘ₗ f - f ∘ₗ ρ g`, whose vanishing is exactly the intertwining condition. Writing the
intertwiner space as the kernel of a single linear map is what makes it visibly compatible with
base change, `L` being flat over `K`. -/
private def intertwiningDefect (ρ : Representation K G V) (σ : Representation K G W) :
    (V →ₗ[K] W) →ₗ[K] (G → (V →ₗ[K] W)) :=
  LinearMap.pi (intertwiningDefectAt ρ σ)

private theorem mem_ker_intertwiningDefect {ρ : Representation K G V}
    {σ : Representation K G W} {f : V →ₗ[K] W} :
    f ∈ LinearMap.ker (intertwiningDefect ρ σ) ↔ ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun g => ?_
  rw [intertwiningDefect, LinearMap.pi_apply, Pi.zero_apply, intertwiningDefectAt_eq_zero_iff]

/-- The intertwiner space is the kernel of the intertwining defect. -/
private def intertwiningMapEquivKerDefect (ρ : Representation K G V)
    (σ : Representation K G W) :
    IntertwiningMap ρ σ ≃ₗ[K] LinearMap.ker (intertwiningDefect ρ σ) where
  toFun f := ⟨f.toLinearMap, mem_ker_intertwiningDefect.mpr f.isIntertwining'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.val, mem_ker_intertwiningDefect.mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification `L ⊗[K] Hom_K(V, W) ≃ Hom_L(L ⊗ V, L ⊗ W)` carries the scalar extension
of the intertwining defect at `g` to the intertwining defect at `g` of the base-changed
representations. -/
theorem intertwiningDefectAt_homBaseChangeEquiv [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) (g : G) (x : L ⊗[K] (V →ₗ[K] W)) :
    intertwiningDefectAt (baseChange L ρ) (baseChange L σ) g
        ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv x) =
      (LinearMap.isBaseChange_baseChangeHom K L V W).equiv
        ((intertwiningDefectAt ρ σ g).lTensor L x) := by
  induction x with
  | tmul a h =>
    simp only [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, LinearMap.baseChangeHom_apply,
      map_smul, intertwiningDefectAt_baseChange]
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]

variable [Module.Free K V] [Module.Finite K V]

/-- The intertwining defect commutes with scalar extension. -/
private theorem intertwiningDefect_homBaseChangeEquiv [Fintype G] [DecidableEq G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (x : L ⊗[K] (V →ₗ[K] W)) :
    intertwiningDefect (baseChange L ρ) (baseChange L σ)
        ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv x)
      = ((TensorProduct.piRight K L L _).trans
          (LinearEquiv.piCongrRight fun _ ↦ (LinearMap.isBaseChange_baseChangeHom K L V W).equiv))
          (TensorProduct.AlgebraTensorModule.lTensor L L (intertwiningDefect ρ σ) x) := by
  funext g
  simp only [intertwiningDefect, LinearMap.pi_apply, intertwiningDefectAt_homBaseChangeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, TensorProduct.piRight_apply]
  -- `x ↦ (L ⊗ defect) x g` is `L ⊗ (defect at g)`
  congr 1
  induction x <;> simp_all

/-- Pulling back the base-changed intertwining kernel along scalar extension of linear maps gives
the kernel of the scalar-extended defect. -/
private theorem comap_ker_intertwiningDefect_baseChange [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Submodule.comap ((LinearMap.isBaseChange_baseChangeHom K L V W).equiv :
        L ⊗[K] (V →ₗ[K] W) →ₗ[L] _)
        (LinearMap.ker (intertwiningDefect (baseChange L ρ) (baseChange L σ)))
      = LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor L L
          (intertwiningDefect ρ σ)) := by
  classical
  let _ := Fintype.ofFinite G
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    intertwiningDefect_homBaseChangeEquiv]
  exact ((TensorProduct.piRight K L L (fun _ : G ↦ V →ₗ[K] W)).trans
    (LinearEquiv.piCongrRight fun _ : G ↦
      (LinearMap.isBaseChange_baseChangeHom K L V W).equiv)).map_eq_zero_iff

/-- Flat scalar extension commutes with the intertwiner space for a finite monoid and a finite
free source module. On pure tensors this is scalar multiplication of the base-changed
intertwining map (`Representation.intertwiningMapBaseChangeEquiv_tmul`). -/
noncomputable def intertwiningMapBaseChangeEquiv
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W) :
    L ⊗[K] IntertwiningMap ρ σ ≃ₗ[L] IntertwiningMap (baseChange L ρ) (baseChange L σ) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl L L)
      (intertwiningMapEquivKerDefect ρ σ)).trans <|
    (LinearMap.tensorKerEquiv L L (intertwiningDefect ρ σ)).trans <|
      (LinearEquiv.ofEq _ _ (comap_ker_intertwiningDefect_baseChange ρ σ).symm).trans <|
        (LinearEquiv.ofSubmodule' (LinearMap.isBaseChange_baseChangeHom K L V W).equiv _).trans
          (intertwiningMapEquivKerDefect (baseChange L ρ) (baseChange L σ)).symm

/-- Scalar extension of the intertwiner space sends a pure tensor to the corresponding scalar
multiple of the base-changed intertwining map. -/
@[simp]
theorem intertwiningMapBaseChangeEquiv_tmul
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (a : L) (f : IntertwiningMap ρ σ) :
    ρ.intertwiningMapBaseChangeEquiv σ (a ⊗ₜ[K] f) = a • f.baseChange L := by
  ext v
  simp [intertwiningMapBaseChangeEquiv, intertwiningMapEquivKerDefect, IsBaseChange.equiv_tmul]

/-- The inverse comparison sends a base-changed intertwining map to its canonical pure tensor. -/
@[simp]
theorem intertwiningMapBaseChangeEquiv_symm_baseChange
    [Module.Flat K L] [Finite G]
    (ρ : Representation K G V) (σ : Representation K G W)
    (f : IntertwiningMap ρ σ) :
    (ρ.intertwiningMapBaseChangeEquiv σ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [LinearEquiv.symm_apply_eq, intertwiningMapBaseChangeEquiv_tmul, one_smul]

end Representation

end Intertwiner

section LinHom

open TensorProduct

variable {K : Type*} {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

namespace Representation

/-- **Scalar extension commutes with the representation on `Hom`.** For `V` finite projective, the
identification `L ⊗_K Hom_K(V, W) ≃ Hom_L(L ⊗_K V, L ⊗_K W)` intertwines the scalar extension of
`linHom ρ σ` with `linHom` of the scalar extensions. -/
noncomputable def baseChangeLinHomEquiv [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) :
    (baseChange L (linHom ρ σ)).Equiv (linHom (baseChange L ρ) (baseChange L σ)) :=
  .mk (LinearMap.isBaseChange_baseChangeHom K L V W).equiv fun g ↦ LinearMap.ext fun x ↦ by
    induction x with
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul a f =>
      ext v
      simp [IsBaseChange.equiv_tmul, linHom_apply, LinearMap.baseChange_comp]

/-- `Representation.baseChangeLinHomEquiv` sends `a ⊗ f` to `a` times the scalar extension of
`f`. -/
@[simp]
theorem baseChangeLinHomEquiv_tmul [Module.Projective K V] [Module.Finite K V]
    (ρ : Representation K G V) (σ : Representation K G W) (a : L) (f : V →ₗ[K] W) :
    baseChangeLinHomEquiv ρ σ (a ⊗ₜ f) = a • f.baseChange L := by
  simp [baseChangeLinHomEquiv, IsBaseChange.equiv_tmul]

end Representation

end LinHom

namespace TauCeti

section PermutationRepresentation

section PermutationModule

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

/-- **The base change of a permutation representation is the permutation representation over the
target ring**: extending the scalars of `R[X]` along the structure map `R → A` of an
`R`-algebra `A` gives `A[X]`, equivariantly for a monoid acting on `X`. Nothing is asked of that
structure map — `A` need not contain `R` — beyond its being an `R`-algebra. Both sides are free on
the basis `X` and the identification matches those basis vectors, which the two actions permute in
the same way. -/
noncomputable def baseChangeOfMulActionEquiv :
    (Representation.baseChange A (Representation.ofMulAction R G X)).Equiv
      (Representation.ofMulAction A G X) :=
  Representation.Equiv.mk
    (((MonoidAlgebra.basis X R).baseChange A).equiv (MonoidAlgebra.basis X A) (Equiv.refl X))
    fun g => by
      have h (x : X) :
          ((MonoidAlgebra.basis X R).baseChange A).equiv (MonoidAlgebra.basis X A)
              (Equiv.refl X) (1 ⊗ₜ[R] MonoidAlgebra.single x 1) = MonoidAlgebra.single x 1 := by
        simpa only [Module.Basis.baseChange_apply, MonoidAlgebra.basis_apply, Equiv.refl_apply]
          using (((MonoidAlgebra.basis X R).baseChange A).equiv_apply x
            (MonoidAlgebra.basis X A) (Equiv.refl X))
      apply ((MonoidAlgebra.basis X R).baseChange A).ext
      intro x
      simp [Module.Basis.baseChange_apply, h]

variable {R A X}

/-- `TauCeti.baseChangeOfMulActionEquiv` on the pure tensors spanning the scalar extension. -/
@[simp]
theorem baseChangeOfMulActionEquiv_tmul_single (a : A) (x : X) (r : R) :
    baseChangeOfMulActionEquiv R A G X (a ⊗ₜ[R] MonoidAlgebra.single x r)
      = MonoidAlgebra.single x (r • a) := by
  have h : baseChangeOfMulActionEquiv R A G X (1 ⊗ₜ[R] MonoidAlgebra.single x 1) =
      MonoidAlgebra.single x 1 := by
    simpa only [baseChangeOfMulActionEquiv, Representation.Equiv.mk_apply,
      Module.Basis.baseChange_apply, MonoidAlgebra.basis_apply, Equiv.refl_apply]
      using (((MonoidAlgebra.basis X R).baseChange A).equiv_apply x
        (MonoidAlgebra.basis X A) (Equiv.refl X))
  have ht : a ⊗ₜ[R] MonoidAlgebra.single x r =
      (r • a) • (1 ⊗ₜ[R] MonoidAlgebra.single x 1) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [TensorProduct.smul_tmul]
    simp only [MonoidAlgebra.smul_single', mul_one]
  rw [ht, map_smul, h]
  simp only [MonoidAlgebra.smul_single', mul_one]

/-- `TauCeti.baseChangeOfMulActionEquiv` carries the element of `A[X]` supported at `x` with
coefficient `a` back to the pure tensor `a ⊗ₜ single x 1`; at `a = 1` this matches the two bases. -/
@[simp]
theorem baseChangeOfMulActionEquiv_symm_single (a : A) (x : X) :
    (baseChangeOfMulActionEquiv R A G X).symm (MonoidAlgebra.single x a)
      = a ⊗ₜ[R] MonoidAlgebra.single x 1 := by
  have h : baseChangeOfMulActionEquiv R A G X (a ⊗ₜ[R] MonoidAlgebra.single x 1)
      = MonoidAlgebra.single x a := by
    rw [baseChangeOfMulActionEquiv_tmul_single, one_smul]
  rw [← h, Representation.Equiv.symm_apply_apply]

/-- On `1 ⊗ x` the identification `A ⊗_R R[G] ≅ A[G]` extends the coefficients of `x` along the
structure map `R → A`. -/
theorem baseChangeOfMulActionEquiv_one_tmul (x : MonoidAlgebra R G) :
    baseChangeOfMulActionEquiv R A G G (1 ⊗ₜ x) =
      MonoidAlgebra.mapAlgHom G (Algebra.ofId R A) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  | single g r => simp [Algebra.smul_def]

/-- The identification `A ⊗_R R[X] ≅ A[X]` maps `1 ⊗ v` to `v` with its coefficients mapped to
`A`. -/
@[simp]
theorem coeff_baseChangeOfMulActionEquiv_one_tmul (v : MonoidAlgebra R X) (x : X) :
    (baseChangeOfMulActionEquiv R A G X (1 ⊗ₜ v)).coeff x = algebraMap R A (v.coeff x) := by
  classical
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [TensorProduct.tmul_add, map_add, MonoidAlgebra.coeff_add, add_apply, hv,
      hw]
  | single y r =>
    rw [baseChangeOfMulActionEquiv_tmul_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp [Algebra.smul_def]

end PermutationModule

section Comap

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

/-- **The base change of a permutation module is a permutation representation.** At `R = ℤ` this
says that extending the scalars of the permutation lattice `ℤ[X] = X →₀ ℤ` along `ℤ → A` gives the
permutation representation `A[X]`: the reduction of `ℤ[X]` modulo a prime is `k[X]`, and its
rationalization is `ℚ[X]`. It is `TauCeti.ofDistribMulActionComapEquiv` base-changed along
`Representation.Equiv.baseChange` and followed by `TauCeti.baseChangeOfMulActionEquiv`. -/
noncomputable def baseChangeComapEquiv :
    (Representation.baseChange A
        (Representation.ofDistribMulAction R G (X →₀ R))).Equiv
      (Representation.ofMulAction A G X) :=
  ((ofDistribMulActionComapEquiv R G X).baseChange A).trans (baseChangeOfMulActionEquiv R A G X)

variable {R A X}

/-- `TauCeti.baseChangeComapEquiv` on the pure tensors spanning the scalar extension. -/
@[simp]
theorem baseChangeComapEquiv_tmul_single (a : A) (x : X) (r : R) :
    baseChangeComapEquiv R A G X (a ⊗ₜ[R] Finsupp.single x r)
      = MonoidAlgebra.single x (r • a) := by
  simp only [baseChangeComapEquiv, Representation.Equiv.trans_apply,
    Representation.Equiv.baseChange_tmul, ofDistribMulActionComapEquiv_apply,
    MonoidAlgebra.ofCoeff_single, baseChangeOfMulActionEquiv_tmul_single]

/-- `TauCeti.baseChangeComapEquiv` carries the element of `A[X]` supported at `x` with coefficient
`a` back to the pure tensor `a ⊗ₜ single x 1`. -/
@[simp]
theorem baseChangeComapEquiv_symm_single (a : A) (x : X) :
    (baseChangeComapEquiv R A G X).symm (MonoidAlgebra.single x a)
      = a ⊗ₜ[R] Finsupp.single x 1 := by
  have h : baseChangeComapEquiv R A G X (a ⊗ₜ[R] Finsupp.single x 1)
      = MonoidAlgebra.single x a := by
    rw [baseChangeComapEquiv_tmul_single, one_smul]
  rw [← h, Representation.Equiv.symm_apply_apply]

end Comap

end PermutationRepresentation

section BaseChangeTprod

open TensorProduct

universe u v w

variable {k : Type u} (k' : Type v) [CommSemiring k] [CommSemiring k'] [Algebra k k']
  {G : Type w} [Monoid G]

/-- **Base change of a tensor product of representations**: extending the scalars of a
tensor product of representations gives the tensor product of the extensions. This is
`AlgebraTensorModule.distribBaseChange` promoted to an equivalence of representations;
the FDRep-level isomorphism `TauCeti.baseChangeFDRepTensorIso` is built from it by
transport along `FDRep.tprodEquiv` on both sides.

The statement follows PaperLib's `baseChangeTprodEquiv` in
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), Apache 2.0. -/
noncomputable def baseChangeTprodEquiv {V W : Type*} [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (Representation.baseChange k' (ρ.tprod σ)).Equiv
      ((Representation.baseChange k' ρ).tprod (Representation.baseChange k' σ)) :=
  .mk (AlgebraTensorModule.distribBaseChange k k' V W) fun g => by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
            simp [Representation.baseChange_apply, Representation.tprod_apply,
              TensorProduct.map_tmul, LinearMap.baseChange_tmul]
        | add x y hx hy =>
            simp only [LinearMap.comp_apply, Representation.baseChange_apply,
              LinearMap.baseChange_tmul, Representation.tprod_apply, TensorProduct.tmul_add,
              map_add] at hx hy ⊢
            rw [hx, hy]
    | add x y hx hy =>
        simp only [LinearMap.comp_apply, map_add, hx, hy]

/-- On pure tensors, `TauCeti.baseChangeTprodEquiv` is
`AlgebraTensorModule.distribBaseChange`: it sends `a ⊗ₜ (v ⊗ₜ w)` to
`(a ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w)`. -/
@[simp]
theorem baseChangeTprodEquiv_tmul {V W : Type*} [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (a : k') (v : V) (w : W) :
    baseChangeTprodEquiv k' ρ σ (a ⊗ₜ (v ⊗ₜ w)) = (a ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w) :=
  AlgebraTensorModule.distribBaseChange_tmul k k' v w a

/-- The linear equivalence underlying `TauCeti.baseChangeTprodEquiv` is
`AlgebraTensorModule.distribBaseChange`. -/
@[simp]
theorem toLinearEquiv_baseChangeTprodEquiv {V W : Type*} [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (baseChangeTprodEquiv k' ρ σ).toLinearEquiv =
      AlgebraTensorModule.distribBaseChange k k' V W :=
  (rfl)

/-- On pure tensors, the inverse of `TauCeti.baseChangeTprodEquiv` multiplies the two
coefficients: it sends `(a ⊗ₜ v) ⊗ₜ (b ⊗ₜ w)` to `(a * b) ⊗ₜ (v ⊗ₜ w)`. -/
@[simp]
theorem baseChangeTprodEquiv_symm_tmul {V W : Type*} [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (a b : k') (v : V) (w : W) :
    (baseChangeTprodEquiv k' ρ σ).symm ((a ⊗ₜ v) ⊗ₜ (b ⊗ₜ w)) = (a * b) ⊗ₜ (v ⊗ₜ w) :=
  AlgebraTensorModule.distribBaseChange_symm_tmul k k' v w a b

end BaseChangeTprod

section FDRepBaseChange

open CategoryTheory MonoidalCategory TensorProduct

universe u v

variable {k : Type u} (k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
  {G : Type v} [Monoid G]

/-- **Base change of an equivariant map.** An equivariant map `V → W` extends to the equivariant
map `k' ⊗[k] V → k' ⊗[k] W` that acts on the second factor. -/
noncomputable def baseChangeFDRepHom {V W : FDRep k G} (φ : V ⟶ W) :
    (FDRep.of (Representation.baseChange k' V.ρ) : FDRep k' G) ⟶
      FDRep.of (Representation.baseChange k' W.ρ) where
  hom := FGModuleCat.ofHom (LinearMap.baseChange k' φ.hom.hom.hom)
  comm g := FGModuleCat.hom_ext <| by
    rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
      FDRep.hom_hom_action_ρ, FDRep.of_ρ', FDRep.of_ρ', Representation.baseChange_apply,
      Representation.baseChange_apply, FGModuleCat.hom_hom_ofHom,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange k') (FDRep.hom_hom_hom_comm φ g)

/-- The linear map underlying the base change of an equivariant map is the base change of the
linear map underlying it. -/
@[simp]
theorem baseChangeFDRepHom_hom_hom_hom {V W : FDRep k G} (φ : V ⟶ W) :
    (baseChangeFDRepHom k' φ).hom.hom.hom = LinearMap.baseChange k' φ.hom.hom.hom := (rfl)

-- Proved by `TauCeti.baseChangeFDRepHom_hom_hom_hom` followed by
-- `LinearMap.baseChange_eq_lTensor`. This is the reading
-- `TauCeti.shortExact_map_baseChangeFDRep` needs, the flatness lemmas being stated for
-- `LinearMap.lTensor`.
/-- **The function underlying the base change of an equivariant map is `LinearMap.lTensor k'`** of
the function underlying it, the two maps differing only in the ring they are linear over. -/
theorem coe_baseChangeFDRepHom_hom_hom_hom {V W : FDRep k G} (φ : V ⟶ W) :
    ⇑(baseChangeFDRepHom k' φ).hom.hom.hom = ⇑(LinearMap.lTensor k' φ.hom.hom.hom) := by
  rw [baseChangeFDRepHom_hom_hom_hom, LinearMap.baseChange_eq_lTensor]

/-- **Base change of equivariant maps is additive.** -/
theorem baseChangeFDRepHom_add {V W : FDRep k G} (φ ψ : V ⟶ W) :
    baseChangeFDRepHom k' (φ + ψ) = baseChangeFDRepHom k' φ + baseChangeFDRepHom k' ψ :=
  Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by simp [LinearMap.baseChange_add]

-- The body is exposed because the type of `(baseChangeFDRep k').map φ` mentions
-- `(baseChangeFDRep k').obj`, so `TauCeti.baseChangeFDRep_map` does not even typecheck against an
-- opaque `obj`. The body of `TauCeti.baseChangeFDRepHom` remains unexposed, with its underlying
-- linear map described by `TauCeti.baseChangeFDRepHom_hom_hom_hom`.
/-- **Scalar extension as a functor on finitely generated representations.** Over commutative
rings, it sends a representation `V` of `G` over `k` to `k' ⊗[k] V` with `g` acting by
`1 ⊗ V.ρ g`, and an
equivariant map to its base change. -/
@[expose]
noncomputable def baseChangeFDRep : FDRep k G ⥤ FDRep k' G where
  obj V := FDRep.of (Representation.baseChange k' V.ρ)
  map φ := baseChangeFDRepHom k' φ
  map_id V := Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by simp [LinearMap.baseChange_id]
  map_comp φ ψ := Action.hom_ext _ _ <| FGModuleCat.hom_ext <| by
    simp [LinearMap.baseChange_comp]

-- Deliberately not a `simp` lemma: it is an equation between *objects* of `FDRep k' G`, which
-- has no business in the global `simp` set.
/-- The functor takes a representation to its scalar extension. -/
theorem baseChangeFDRep_obj (V : FDRep k G) :
    (baseChangeFDRep k').obj V = FDRep.of (Representation.baseChange k' V.ρ) := (rfl)

-- Deliberately not a `simp` lemma, for two independent reasons. At default priority it pre-empts
-- `Functor.map_id`, `Functor.map_comp` and `Functor.map_add`. And even at low priority, rewriting
-- with it leaves the surrounding implicit object arguments as `(baseChangeFDRep k').obj _`, while
-- the right-hand side has objects `FDRep.of _`; these agree only above reducible transparency, so
-- `eq_self` and `baseChangeFDRepHom_hom_hom_hom` no longer match.
/-- The functor takes an equivariant map to its base change. -/
theorem baseChangeFDRep_map {V W : FDRep k G} (φ : V ⟶ W) :
    (baseChangeFDRep k').map φ = baseChangeFDRepHom k' φ := (rfl)

instance : (baseChangeFDRep (k := k) k' (G := G)).Additive where
  map_add {_ _ φ ψ} := baseChangeFDRepHom_add k' φ ψ

/-- **The tensor unit is preserved**: `k' ⊗[k] k` is the trivial representation on `k'`. -/
noncomputable def baseChangeFDRepUnitIso :
    (FDRep.of (Representation.baseChange k' (𝟙_ (FDRep k G)).ρ) : FDRep k' G) ≅
      𝟙_ (FDRep k' G) :=
  (AlgebraTensorModule.rid k k' k').toFDRepIso fun g z => by
    rw [FDRep.of_ρ', Representation.baseChange_apply, FDRep.tensorUnit_ρ, FDRep.tensorUnit_ρ]
    induction z using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y _ _ => simp_all

/-- **Tensor products are preserved**: extending the scalars of a tensor product of
representations gives the tensor product over `k'` of the extensions. This is
`TauCeti.baseChangeTprodEquiv` transported along `FDRep.tprodEquiv` on both sides. -/
noncomputable def baseChangeFDRepTensorIso (X Y : FDRep k G) :
    (FDRep.of (Representation.baseChange k' (X ⊗ Y).ρ) : FDRep k' G) ≅
      FDRep.of (Representation.baseChange k' X.ρ) ⊗
        FDRep.of (Representation.baseChange k' Y.ρ) :=
  let E : (Representation.baseChange k' (X ⊗ Y).ρ).Equiv
      ((FDRep.of (Representation.baseChange k' X.ρ) ⊗
        FDRep.of (Representation.baseChange k' Y.ρ)).ρ) :=
    -- The second `.trans` step composes with `FDRep.tprodEquiv` applied to the
    -- `FDRep.of`-wrapped base changes; its source is stated with `(FDRep.of ρ).ρ`,
    -- which is `ρ` by `FDRep.of_ρ'` (`rfl`), so it matches the target of
    -- `baseChangeTprodEquiv k' X.ρ Y.ρ` only through that identification.
    (((FDRep.tprodEquiv X Y).baseChange k').trans (baseChangeTprodEquiv k' X.ρ Y.ρ)).trans
      (FDRep.tprodEquiv (FDRep.of (Representation.baseChange k' X.ρ))
        (FDRep.of (Representation.baseChange k' Y.ρ))).symm
  E.toLinearEquiv.toFDRepIso fun g x => by
    rw [FDRep.of_ρ']; exact E.isIntertwining _ _ g x

end FDRepBaseChange

end TauCeti

end BaseChangeConstructions

/-! ### `ZMod n`-representations as their own reductions -/

open TensorProduct

namespace Representation

variable {n : ℕ} {G : Type*} [Monoid G] {W : Type*} [AddCommGroup W] [Module (ZMod n) W]

/-- **The reduction of a `ZMod n`-module is itself**: `r ⊗ w ↦ r • w` is a `G`-equivariant
`ZMod n`-linear isomorphism `ZMod n ⊗_ℤ W ≃ W` for every representation `ρ` of `G` over
`ZMod n`. It is Mathlib's `TensorProduct.lidOfCompatibleSMul`, which applies because every element
of `ZMod n` is the image of an integer. -/
noncomputable def baseChangeRestrictScalarsIntEquiv (ρ : Representation (ZMod n) G W) :
    (baseChange (ZMod n) (ρ.restrictScalars ℤ)).Equiv ρ :=
  haveI : CompatibleSMul ℤ (ZMod n) (ZMod n) W :=
    .of_algebraMap_surjective _ _ ZMod.intCast_surjective
  .mk (TensorProduct.lidOfCompatibleSMul ℤ (ZMod n) W) fun g ↦ by
    ext w
    simp [TensorProduct.lidOfCompatibleSMul_tmul, baseChange_apply]

/-- The equivalence `ZMod n ⊗_ℤ W ≃ W` is the scalar multiplication on pure tensors. -/
@[simp]
theorem baseChangeRestrictScalarsIntEquiv_tmul (ρ : Representation (ZMod n) G W) (r : ZMod n)
    (w : W) : ρ.baseChangeRestrictScalarsIntEquiv (r ⊗ₜ w) = r • w := by
  rw [baseChangeRestrictScalarsIntEquiv, Equiv.mk_apply, TensorProduct.lidOfCompatibleSMul_tmul]

end Representation
