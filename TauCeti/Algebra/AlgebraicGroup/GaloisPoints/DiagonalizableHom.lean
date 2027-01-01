/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.ScalarMap
public import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Conjugacy classes of homomorphisms from a diagonalizable group

Let `G = Spec H` be an affine group over `k`, let `X` be a commutative group, and let `D(X)` be the
diagonalizable group with character group `X`. For a commutative `k`-algebra `L`, the group `G(L)`
acts by conjugation on the homomorphisms `D(X)_L → G_L`, which are given by their coordinate maps
`L ⊗[k] H →ₐc[L] L[X]`. This file studies the set `TauCeti.DiagonalizableHomClasses k H X L` of the
conjugacy classes. For `X = ℤ` these are the conjugacy classes of cocharacters of `G_L`.

The conjugacy classes are functorial in `G` and in the `k`-algebra `L`. In particular `Gal(L/k)`
acts on them, and it fixes the classes of the homomorphisms defined over `k`. If `L` is an algebraic
extension of a field `k` and `G` is of finite type, every class has an open stabilizer.

Suppose now that `L` is an algebraically closed field and `G` is of finite type. Then extension of
scalars to any nonzero `L`-algebra is injective on conjugacy classes. Indeed a conjugating element
with values in `M` has values in an `L`-subalgebra `A` of `M` of finite type, and it can be
specialized along a homomorphism `A → L`, which exists by the Nullstellensatz.

## Main definitions

* The action of `TauCeti.GaloisPoints k H L` by conjugation on the homomorphisms `D(X)_L → G_L`.
* `TauCeti.DiagonalizableHomClasses k H X L`: the set of conjugacy classes.
* `TauCeti.DiagonalizableHomClasses.map`, `TauCeti.DiagonalizableHomClasses.mapScalars`:
  functoriality in `G` and in `L`.
* The action of `Gal(L/k)` on the conjugacy classes.

## Main results

* `TauCeti.DiagonalizableHomClasses.mapScalars_injective`: extension of scalars from an
  algebraically closed field is injective.
* `TauCeti.DiagonalizableHomClasses.mapScalars_eq_mapScalars_of_forall_smul_eq`: extension of
  scalars of a Galois-invariant class does not depend on the embedding.
* `TauCeti.DiagonalizableHomClasses.isOpen_stabilizer`: the stabilizer of a class is open.
* `TauCeti.DiagonalizableHomClasses.mk_eq_mk_iff_of_isCentralPoint`: a central homomorphism is the
  only element of its class.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c, on diagonalizable groups.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace GaloisPoints

variable {k L M H H' X : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommSemiring M] [Algebra k M] [CommSemiring H] [HopfAlgebra k H]
  [CommSemiring H'] [HopfAlgebra k H'] [CommMonoid X]

/-- The group `G(L)` acts on the homomorphisms `D(X)_L → G_L` by conjugation. -/
noncomputable instance : SMul (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] MonoidAlgebra L X) where
  smul g f := f.comp (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)).toBialgHom

/-- The action of `G(L)` on the homomorphisms `D(X)_L → G_L` is conjugation. -/
theorem smul_diagonalizableHom_def (g : GaloisPoints k H L)
    (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    g • f = f.comp
      (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)).toBialgHom :=
  (rfl)

noncomputable instance :
    MulAction (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] MonoidAlgebra L X) where
  one_smul f := BialgHom.coe_toAlgHom_injective <| by
    simp [smul_diagonalizableHom_def]
  mul_smul g g' f := BialgHom.coe_toAlgHom_injective <| by
    simp [smul_diagonalizableHom_def, HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_assoc]

/-- The point of `G` with values in `L[X]` given by a homomorphism `D(X)_L → G_L`. -/
private noncomputable def toPoint (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    WithConv (H →ₐ[k] MonoidAlgebra L X) :=
  AlgHom.baseChangePointsMulEquiv.symm (toConv f.toAlgHom)

private theorem toPoint_apply (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) (h : H) :
    (toPoint f).ofConv h = f (1 ⊗ₜ h) := by
  simp [toPoint]

private theorem toPoint_injective :
    Function.Injective (toPoint : (L ⊗[k] H →ₐc[L] MonoidAlgebra L X) → _) := fun f f' h ↦
  BialgHom.ext_one_tmul fun x ↦ by simpa [toPoint_apply] using congrArg (·.ofConv x) h

variable (k L X) in
/-- The structure map `L → L[X]` as a homomorphism of `k`-algebras. -/
private noncomputable def structureMap : L →ₐ[k] MonoidAlgebra L X :=
  (Algebra.ofId L (MonoidAlgebra L X)).restrictScalars k

private theorem mapAlgHom_comp_structureMap (ι : L →ₐ[k] M) :
    (MonoidAlgebra.mapAlgHom X ι).comp (structureMap k L X) = (structureMap k M X).comp ι := by
  ext x : 1
  simp [structureMap, Algebra.ofId_apply]

/-- In terms of points with values in `L[X]`, conjugation is conjugation by a constant point. -/
private theorem toPoint_smul (g : GaloisPoints k H L) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    toPoint (g • f) = AlgHom.mapValue (structureMap k L X) ((equiv k H L).symm g) * toPoint f *
      (AlgHom.mapValue (structureMap k L X) ((equiv k H L).symm g))⁻¹ := by
  have hg : AlgHom.baseChangePointsMulEquiv.symm
      (AlgHom.mapValue (Algebra.ofId L (MonoidAlgebra L X)) (baseChangeEquiv k L H g)) =
        AlgHom.mapValue (structureMap k L X) ((equiv k H L).symm g) := by
    ext h : 2
    simp [structureMap]
  rw [toPoint, smul_diagonalizableHom_def, HopfAlgebra.toConv_comp_pointConjugationBialgEquiv,
    map_mul, map_mul, map_inv, hg, toPoint]

private theorem toPoint_mapScalars (ι : L →ₐ[k] M) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    toPoint (BialgHom.mapScalars ι f) =
      AlgHom.mapValue (MonoidAlgebra.mapAlgHom X ι) (toPoint f) := by
  ext h : 2
  simp [toPoint_apply]

/-- **Extension of scalars of a conjugate homomorphism** along `ι : L → M`: the image of `g • f` is
the conjugate of the image of `f` by the image of `g` in `G(M)`. -/
theorem mapScalars_smul (ι : L →ₐ[k] M) (g : GaloisPoints k H L)
    (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    BialgHom.mapScalars ι (g • f) = mapValue H ι g • BialgHom.mapScalars ι f := by
  apply toPoint_injective
  have h : (equiv k H M).symm (mapValue H ι g) = AlgHom.mapValue ι ((equiv k H L).symm g) := by
    ext a : 2
    simp
  simp only [toPoint_mapScalars, toPoint_smul, map_mul, map_inv, h, AlgHom.mapValue_mapValue,
    mapAlgHom_comp_structureMap]

/-- The composite of a conjugate `g • f` with a homomorphism `G → G'` over `k` is the conjugate of
the composite of `f` by the image of `g`. -/
theorem smul_diagonalizableHom_comp (φ : H' →ₐc[k] H) (g : GaloisPoints k H L)
    (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    (g • f).comp (Bialgebra.TensorProduct.map (.id L L) φ) =
      map L φ g • f.comp (Bialgebra.TensorProduct.map (.id L L) φ) := by
  rw [smul_diagonalizableHom_def, smul_diagonalizableHom_def, baseChangeEquiv_map]
  refine BialgHom.coe_toAlgHom_injective ?_
  simpa [AlgHom.comp_assoc] using congrArg (f.toAlgHom.comp ·)
    (BialgHom.comp_pointConjugationAlgHom_mapDomain
      (Bialgebra.TensorProduct.map (.id L L) φ) (baseChangeEquiv k L H g)).symm

/-- **Descent of conjugacy.** Let `L` be an algebraically closed field and `G` of finite type. If
the extensions of scalars of two homomorphisms `D(X)_L → G_L` to some nonzero `L`-algebra `M` are
conjugate by an element of `G(M)`, then they are conjugate by an element of `G(L)`. -/
theorem exists_smul_eq_of_smul_mapScalars_eq {k L M H X : Type*} [CommRing k] [Field L]
    [IsAlgClosed L] [Algebra k L] [CommRing M] [Nontrivial M] [Algebra k M] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommMonoid X] (ι : L →ₐ[k] M)
    {f f' : L ⊗[k] H →ₐc[L] MonoidAlgebra L X} {x : GaloisPoints k H M}
    (h : x • BialgHom.mapScalars ι f = BialgHom.mapScalars ι f') :
    ∃ g : GaloisPoints k H L, g • f = f' := by
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower k L M := .of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  -- `x` has values in an `L`-subalgebra `A` of `M` of finite type, which has a point `p` over `L`.
  let F : L ⊗[k] H →ₐ[L] M := AlgHom.liftEquiv k L H M ((equiv k H M).symm x).ofConv
  let A := F.range
  have : Algebra.FiniteType L A := .of_surjective F.rangeRestrict F.rangeRestrict_surjective
  obtain ⟨p⟩ := nonempty_algHom (k := L) (K := L) (A := A)
  let i : A →ₐ[k] M := A.val.restrictScalars k
  let j : L →ₐ[k] A := (Algebra.ofId L A).restrictScalars k
  let q : A →ₐ[k] L := p.restrictScalars k
  let y : GaloisPoints k H A := equiv k H A <| toConv <|
    (F.rangeRestrict.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hy : mapValue H i y = x := by
    ext a
    simp [y, i, F]
  have hij : i.comp j = ι := rfl
  have hqj : q.comp j = .id k L := by
    ext a
    simp [q, j, Algebra.ofId_apply]
  -- The conjugacy already holds over `A`, and `p` specializes it to `L`.
  have hA : y • BialgHom.mapScalars j f = BialgHom.mapScalars j f' := by
    refine BialgHom.mapScalars_injective (ι := i) Subtype.val_injective ?_
    rw [mapScalars_smul, hy, BialgHom.mapScalars_mapScalars, BialgHom.mapScalars_mapScalars, hij, h]
  exact ⟨mapValue H q y, by
    simpa [mapScalars_smul, hqj] using congrArg (BialgHom.mapScalars q) hA⟩

section Central

variable {k L H X : Type*} [CommSemiring k] [CommRing L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [CommMonoid X] (g : GaloisPoints k H L) {f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X}

/-- Conjugation fixes the central homomorphisms. -/
theorem smul_diagonalizableHom_eq_self_of_isCentralPoint
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom)) : g • f = f := by
  refine BialgHom.coe_toAlgHom_injective ?_
  rw [smul_diagonalizableHom_def, BialgHom.comp_toAlgHom,
    HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  exact hf.comp_pointConjugationAlgHom_eq_self _

/-- A conjugate of a homomorphism is central exactly when the homomorphism is. -/
@[simp]
theorem isCentralPoint_smul_diagonalizableHom_iff :
    HopfAlgebra.IsCentralPoint (toConv (g • f).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv f.toAlgHom) := by
  rw [← HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff
    (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)) (toConv f.toAlgHom),
    BialgHom.mapDomain_apply, smul_diagonalizableHom_def, BialgHom.comp_toAlgHom, ofConv_toConv]

end Central

end GaloisPoints

/-! ### Conjugacy classes -/

section Classes

variable (k H X L : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H] [CommMonoid X]

/-- The set of conjugacy classes, under `G(L)`, of homomorphisms `D(X)_L → G_L` from the
diagonalizable group with character group `X` to the affine group `G = Spec H` over `k`. -/
def DiagonalizableHomClasses : Type _ :=
  MulAction.orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] MonoidAlgebra L X)

end Classes

namespace DiagonalizableHomClasses

section Functoriality

variable {k H H' X L M N : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommSemiring M] [Algebra k M] [CommSemiring N] [Algebra k N] [CommSemiring H] [HopfAlgebra k H]
  [CommSemiring H'] [HopfAlgebra k H'] [CommMonoid X]

/-- The conjugacy class of a homomorphism `D(X)_L → G_L`. -/
noncomputable def mk (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) : DiagonalizableHomClasses k H X L :=
  Quotient.mk _ f

/-- Every conjugacy class is the class of a homomorphism. -/
theorem mk_surjective : Function.Surjective (mk : _ → DiagonalizableHomClasses k H X L) :=
  Quotient.mk_surjective

/-- To prove a statement about all conjugacy classes it suffices to prove it for the class of each
homomorphism. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : DiagonalizableHomClasses k H X L → Prop} (h : ∀ f, P (mk f)) (c) : P c :=
  Quotient.ind h c

/-- Two homomorphisms have the same class exactly when they are conjugate. -/
theorem mk_eq_mk_iff {f f' : L ⊗[k] H →ₐc[L] MonoidAlgebra L X} :
    mk f = mk f' ↔ ∃ g : GaloisPoints k H L, g • f = f' :=
  MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq

/-- Conjugate homomorphisms have the same class. -/
@[simp]
theorem mk_smul (g : GaloisPoints k H L) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    mk (g • f) = mk f :=
  (mk_eq_mk_iff.2 ⟨g, rfl⟩).symm

/-- The map on conjugacy classes `[f] ↦ [φ ∘ f]` of a homomorphism `G → G'` over `k`, given by its
coordinate map `φ`. -/
noncomputable def map (φ : H' →ₐc[k] H) :
    DiagonalizableHomClasses k H X L → DiagonalizableHomClasses k H' X L :=
  MulActionHom.orbitRelQuotientMap (σ := GaloisPoints.map L φ)
    ⟨fun f ↦ f.comp (Bialgebra.TensorProduct.map (.id L L) φ),
      GaloisPoints.smul_diagonalizableHom_comp φ⟩

/-- The image of the class of `f` is the class of the composite of `f` with `G → G'`. -/
@[simp]
theorem map_mk (φ : H' →ₐc[k] H) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    map φ (mk f) = mk (f.comp (Bialgebra.TensorProduct.map (.id L L) φ)) :=
  MulActionHom.orbitRelQuotientMap_mk _ f

/-- The identity of `G` induces the identity on conjugacy classes. -/
@[simp]
theorem map_id (c : DiagonalizableHomClasses k H X L) : map (.id k H) c = c := by
  induction c with
  | h f => rw [map_mk, TauCeti.Bialgebra.TensorProduct.map_id, BialgHom.comp_id]

/-- The map on conjugacy classes respects composition of homomorphisms. -/
@[simp]
theorem map_map {H'' : Type*} [CommSemiring H''] [HopfAlgebra k H''] (φ : H' →ₐc[k] H)
    (ψ : H'' →ₐc[k] H') (c : DiagonalizableHomClasses k H X L) :
    map ψ (map φ c) = map (φ.comp ψ) c := by
  induction c with
  | h f => simp only [map_mk, TauCeti.Bialgebra.TensorProduct.map_id_comp, BialgHom.comp_assoc]

/-- Extension of scalars of conjugacy classes along a homomorphism `ι : L → M` of `k`-algebras. -/
noncomputable def mapScalars (ι : L →ₐ[k] M) :
    DiagonalizableHomClasses k H X L → DiagonalizableHomClasses k H X M :=
  MulActionHom.orbitRelQuotientMap (σ := GaloisPoints.mapValue H ι)
    ⟨BialgHom.mapScalars ι, GaloisPoints.mapScalars_smul ι⟩

/-- The extension of scalars of the class of `f` is the class of the extension of scalars of `f`. -/
@[simp]
theorem mapScalars_mk (ι : L →ₐ[k] M) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    mapScalars ι (mk f) = mk (BialgHom.mapScalars ι f) :=
  MulActionHom.orbitRelQuotientMap_mk _ f

/-- Extension of scalars of conjugacy classes along the identity changes nothing. -/
@[simp]
theorem mapScalars_id (c : DiagonalizableHomClasses k H X L) : mapScalars (.id k L) c = c := by
  induction c with
  | h f => rw [mapScalars_mk, BialgHom.mapScalars_id]

/-- Extension of scalars of conjugacy classes in two steps. -/
@[simp]
theorem mapScalars_mapScalars (κ : M →ₐ[k] N) (ι : L →ₐ[k] M)
    (c : DiagonalizableHomClasses k H X L) :
    mapScalars κ (mapScalars ι c) = mapScalars (κ.comp ι) c := by
  induction c with
  | h f => simp only [mapScalars_mk, BialgHom.mapScalars_mapScalars]

/-- Extension of scalars of conjugacy classes is natural in the group. -/
theorem map_mapScalars (φ : H' →ₐc[k] H) (ι : L →ₐ[k] M) (c : DiagonalizableHomClasses k H X L) :
    map φ (mapScalars ι c) = mapScalars ι (map φ c) := by
  induction c with
  | h f => simp only [mapScalars_mk, map_mk, BialgHom.mapScalars_comp_map]

/-! ### The Galois action -/

/-- The automorphisms `σ` of `L` over `k` act on the conjugacy classes of homomorphisms
`D(X)_L → G_L` by `σ • [f] = [σ f]`, where `σ f` is obtained by applying `σ` to the coefficients
of `f`. -/
noncomputable instance : MulAction (L ≃ₐ[k] L) (DiagonalizableHomClasses k H X L) where
  smul σ := mapScalars (σ : L →ₐ[k] L)
  one_smul := mapScalars_id
  mul_smul σ τ c := (mapScalars_mapScalars (σ : L →ₐ[k] L) (τ : L →ₐ[k] L) c).symm

/-- The Galois action on conjugacy classes is extension of scalars along the automorphism. -/
theorem smul_def (σ : L ≃ₐ[k] L) (c : DiagonalizableHomClasses k H X L) :
    σ • c = mapScalars (σ : L →ₐ[k] L) c :=
  (rfl)

/-- The Galois conjugate of the class of `f` is the class of the Galois conjugate of `f`. -/
@[simp]
theorem smul_mk (σ : L ≃ₐ[k] L) (f : L ⊗[k] H →ₐc[L] MonoidAlgebra L X) :
    σ • mk f = mk (BialgHom.mapScalars (σ : L →ₐ[k] L) f) :=
  mapScalars_mk _ f

/-- The extension of scalars of `σ • c` along `ι` is the extension of scalars of `c` along
`ι ∘ σ`. -/
@[simp]
theorem mapScalars_smul (ι : L →ₐ[k] M) (σ : L ≃ₐ[k] L) (c : DiagonalizableHomClasses k H X L) :
    mapScalars ι (σ • c) = mapScalars (ι.comp (σ : L →ₐ[k] L)) c :=
  mapScalars_mapScalars ι _ c

/-- **Transport of invariance.** Suppose that a class `c` over `L` and a class `d` over `N` agree
over `M`. Let `T` be an endomorphism of `M` which restricts to automorphisms `σ` of `L` and `ρ` of
`N`. If `ρ` fixes `d` and extension of scalars from `L` to `M` is injective on classes, then `σ`
fixes `c`. -/
theorem smul_eq_self_of_mapScalars_eq {c : DiagonalizableHomClasses k H X L}
    {d : DiagonalizableHomClasses k H X N} {ι : L →ₐ[k] M} {j : N →ₐ[k] M}
    (hι : Function.Injective
      (mapScalars ι : DiagonalizableHomClasses k H X L → DiagonalizableHomClasses k H X M))
    (h : mapScalars ι c = mapScalars j d) {σ : L ≃ₐ[k] L} {ρ : N ≃ₐ[k] N} {T : M →ₐ[k] M}
    (hσ : T.comp ι = ι.comp (σ : L →ₐ[k] L)) (hρ : T.comp j = j.comp (ρ : N →ₐ[k] N))
    (hd : ρ • d = d) : σ • c = c :=
  hι <| by rw [mapScalars_smul, ← hσ, ← mapScalars_mapScalars, h, mapScalars_mapScalars, hρ,
    ← mapScalars_smul, hd]

/-- The map on conjugacy classes of a homomorphism over `k` is Galois equivariant. -/
@[simp]
theorem map_smul (φ : H' →ₐc[k] H) (σ : L ≃ₐ[k] L) (c : DiagonalizableHomClasses k H X L) :
    map φ (σ • c) = σ • map φ c :=
  map_mapScalars φ _ c

end Functoriality

/-! ### Central homomorphisms -/

/-- A homomorphism is conjugate to a central one exactly when they are equal. -/
theorem mk_eq_mk_iff_of_isCentralPoint {k H X L : Type*} [CommSemiring k] [CommRing L] [Algebra k L]
    [CommRing H] [HopfAlgebra k H] [CommMonoid X] {f f' : L ⊗[k] H →ₐc[L] MonoidAlgebra L X}
    (hf' : HopfAlgebra.IsCentralPoint (toConv f'.toAlgHom)) : mk f = mk f' ↔ f = f' := by
  rw [mk_eq_mk_iff]
  simp [smul_eq_iff_eq_inv_smul,
    GaloisPoints.smul_diagonalizableHom_eq_self_of_isCentralPoint _ hf']

/-! ### Algebraic and algebraically closed extensions -/

/-- **Extension of scalars from an algebraically closed field `L` is injective on conjugacy
classes**, for a group of finite type. The target is any nonzero commutative `L`-algebra, for
instance a larger field. -/
theorem mapScalars_injective {k H X L M : Type*} [CommRing k] [Field L] [IsAlgClosed L]
    [Algebra k L] [CommRing M] [Nontrivial M] [Algebra k M] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommMonoid X] (ι : L →ₐ[k] M) :
    Function.Injective
      (mapScalars ι : DiagonalizableHomClasses k H X L → DiagonalizableHomClasses k H X M) := by
  intro c c' h
  induction c with | h f
  induction c' with | h f'
  rw [mapScalars_mk, mapScalars_mk, mk_eq_mk_iff] at h
  obtain ⟨x, hx⟩ := h
  exact mk_eq_mk_iff.2 (GaloisPoints.exists_smul_eq_of_smul_mapScalars_eq ι hx)

/-- **Extension of scalars of a Galois-invariant class does not depend on the embedding.** Let
`L` be a normal extension of the field `k`. If a class is fixed by `Gal(L/k)`, any two embeddings of
`L` into an extension `M` give the same class over `M`. -/
theorem mapScalars_eq_mapScalars_of_forall_smul_eq {k H X L M : Type*} [Field k] [Field L]
    [Algebra k L] [Normal k L] [Field M] [Algebra k M] [CommSemiring H] [HopfAlgebra k H]
    [CommMonoid X] {c : DiagonalizableHomClasses k H X L} (hc : ∀ σ : Gal(L/k), σ • c = c)
    (ι ι' : L →ₐ[k] M) : mapScalars ι c = mapScalars ι' c := by
  obtain ⟨σ, rfl⟩ := AlgHom.exists_comp_eq_of_normal ι' ι
  rw [← mapScalars_smul, hc]

/-- An embedding of `F` into an algebraically closed field extends to the algebraic closure
of `F`. -/
private theorem exists_algebraicClosure_comp_eq {k F M : Type*} [Field k] [Field F] [Algebra k F]
    [Field M] [IsAlgClosed M] [Algebra k M] (j : F →ₐ[k] M) :
    ∃ J : AlgebraicClosure F →ₐ[k] M,
      J.comp (IsScalarTower.toAlgHom k F (AlgebraicClosure F)) = j := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  let J : AlgebraicClosure F →ₐ[F] M := IsAlgClosed.lift
  exact ⟨J.restrictScalars k, AlgHom.ext J.commutes⟩

/-- **Comparison of classes over two extensions of `k`.** Let `L` be a normal extension of `k`, `F`
any extension of `k`, and `G` of finite type. Let `c` be a class over `L` fixed by `Gal(L/k)`, and
`d` a class over `F`. If `c` and `d` agree over some field `M` containing `L` and `F`, then they
agree over every algebraically closed field `M'` containing `L` and `F`. -/
theorem mapScalars_eq_mapScalars_of_isAlgClosed {k H X L F M M' : Type*} [Field k] [Field L]
    [Algebra k L] [Normal k L] [Field F] [Algebra k F] [Field M] [Algebra k M] [Field M']
    [IsAlgClosed M'] [Algebra k M'] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommMonoid X] {c : DiagonalizableHomClasses k H X L}
    (hc : ∀ σ : Gal(L/k), σ • c = c) {d : DiagonalizableHomClasses k H X F} {ι : L →ₐ[k] M}
    {j : F →ₐ[k] M} (h : mapScalars ι c = mapScalars j d) (ι' : L →ₐ[k] M') (j' : F →ₐ[k] M') :
    mapScalars ι' c = mapScalars j' d := by
  -- Both `j'` and `j`, the latter followed by `κ`, extend to the algebraic closure `Ω` of `F`.
  let Ω := AlgebraicClosure F
  let j₀ : F →ₐ[k] Ω := IsScalarTower.toAlgHom k F Ω
  let κ : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  obtain ⟨J, hJ⟩ : ∃ J : Ω →ₐ[k] AlgebraicClosure M, J.comp j₀ = κ.comp j :=
    exists_algebraicClosure_comp_eq (κ.comp j)
  obtain ⟨J', hJ'⟩ : ∃ J' : Ω →ₐ[k] M', J'.comp j₀ = j' := exists_algebraicClosure_comp_eq j'
  let ι₀ : L →ₐ[k] Ω := IsAlgClosed.lift
  -- `J` is injective on classes, so `c` and `d` agree over `Ω`.
  have h₀ : mapScalars ι₀ c = mapScalars j₀ d := mapScalars_injective J <| by
    rw [mapScalars_mapScalars, mapScalars_mapScalars, hJ, ← mapScalars_mapScalars κ j, ← h,
      mapScalars_mapScalars]
    exact mapScalars_eq_mapScalars_of_forall_smul_eq hc _ _
  rw [mapScalars_eq_mapScalars_of_forall_smul_eq hc ι' (J'.comp ι₀), ← mapScalars_mapScalars, h₀,
    mapScalars_mapScalars, hJ']

/-- **The stabilizer of a conjugacy class is open** in `Gal(L/k)`, for a group of finite type and an
algebraic extension `L` of the field `k`. -/
theorem isOpen_stabilizer {k H X L : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] [CommSemiring H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommMonoid X] (c : DiagonalizableHomClasses k H X L) :
    IsOpen (MulAction.stabilizer Gal(L/k) c : Set Gal(L/k)) := by
  classical
  induction c with | h f
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let S : Finset L := s.biUnion fun h ↦ (f (1 ⊗ₜ h)).coeff.frange
  have := IntermediateField.finiteDimensional_adjoin (K := k) (S := (S : Set L))
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_)
    (IntermediateField.adjoin k (S : Set L)).fixingSubgroup_isOpen
  rw [MulAction.mem_stabilizer_iff, smul_mk]
  congr 1
  -- `σ` fixes the coefficients of `f` at the generators `h` of the coordinate algebra.
  refine BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext_ring <|
    AlgHom.ext_of_adjoin_eq_top hs fun h hh ↦ ?_
  ext x
  by_cases hx : (f (1 ⊗ₜ h)).coeff x = 0
  · simp [hx]
  · simpa using (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.2
        ⟨h, hh, Finsupp.mem_frange.2 ⟨hx, x, rfl⟩⟩))

end DiagonalizableHomClasses

end TauCeti
