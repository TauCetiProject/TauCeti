/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.DivisionAlgebra.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.GeneralLinear
public import TauCeti.Algebra.CentralSimple.Splitting
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Central.BaseChange
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# Unit groups of central simple algebras are inner forms of `GLₙ`

Let `A` be a finite free algebra over a commutative ring `k`, and let `GL₁(A)` be its affine group
of units, `S ↦ (A ⊗[k] S)ˣ`. An isomorphism `e : L ⊗[k] A ≃ L ⊗[k] B` of algebras over an
extension `L` of `k` induces an isomorphism `ψ` over `L` from `GL₁(A)` to `GL₁(B)`. We show that
this construction commutes with the action of `σ ∈ Aut(L/k)` by conjugation
(`TauCeti.UnitGroup.scalarConj_mapBaseChange`), and that it turns the conjugation by a unit `u` of
`L ⊗[k] A` into the inner automorphism `Ad(u)` (`TauCeti.UnitGroup.mapBaseChange_eq_conjIso_hom`).

Let `k` and `L` be fields and `A` central simple. By the theorem of Skolem and Noether the
automorphism `e⁻¹ ∘ σ(e)` of `L ⊗[k] A` is conjugation by a unit. Hence `σ(ψ) = ψ ∘ Ad(g)` for a
point `g` of `GL₁(A)` over `L`, that is, `GL₁(B)` is an inner form of `GL₁(A)`. For `A = Mₙ(k)` this
says that the unit group of a central simple algebra of degree `n` is an inner form of `GLₙ`. The
unit group of a quaternion division algebra is therefore an inner form of `GL₂`. In characteristic
zero it is not quasi-split, by `TauCeti.UnitGroup.not_isBorel_quaternion`. This is the standard
example of an inner form of a split group that is not quasi-split.

The relation `σ(ψ) = ψ ∘ Ad(g)` is stated in coordinates, which reverses the order of composition,
in the form that `TauCeti.GaloisPoints.mapOver_inv_smul` uses.

## Main declarations

* `TauCeti.UnitGroup.galoisPointsMulEquiv`: the points of `GL₁(A)` over `L` are the units of
  `L ⊗[k] A`, compatibly with the Galois actions.
* `TauCeti.UnitGroup.scalarConj_mapBaseChange`: Galois equivariance.
* `TauCeti.UnitGroup.scalarConj_mapBaseChangeIso_hom`: if `σ(e) = e ∘ Ad(u)`, then
  `σ(ψ) = ψ ∘ Ad(u)`.
* `TauCeti.UnitGroup.exists_scalarConj_mapBaseChangeIso_hom_eq`: the unit groups of forms of a
  central simple algebra are inner forms of its unit group.
* `TauCeti.UnitGroup.exists_iso_generalLinear_of_algEquiv_matrix`,
  `TauCeti.UnitGroup.exists_iso_generalLinear_of_isSplittingField`,
  `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear`: the unit group of a central simple algebra
  of degree `n` is an inner form of `GLₙ`.
* `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear_two_and_not_isBorel_quaternion`: the unit
  group of a quaternion division algebra is an inner form of `GL₂` that is not quasi-split.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.3–2.4.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1.
-/

public section

noncomputable section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

section Tensor

variable {k L A B T : Type*} [CommRing k] [CommRing L] [Algebra k L] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [CommRing T] [Algebra k T] [Algebra L T] [IsScalarTower k L T]

/-- The map `A ⊗[k] T → B ⊗[k] T` obtained from `f ⊗ id : (L ⊗[k] A) ⊗[L] T → (L ⊗[k] B) ⊗[L] T`.
If `s` is a `σ`-semilinear endomorphism of `T`, then conjugating this map by `id ⊗ s` replaces `f`
by its conjugate by `σ`. -/
private theorem insertBaseChangeLeft_symm_map_scalarConj (σ : L ≃ₐ[k] L)
    (f : L ⊗[k] A →ₐ[L] L ⊗[k] B) (s : T →ₐ[k] T) (hs : ∀ (l : L) (t : T), s (l • t) = σ l • s t)
    (x : A ⊗[k] T) :
    (Algebra.TensorProduct.insertBaseChangeLeft k L B T).symm
      (Algebra.TensorProduct.map (f.scalarConj σ) (.id L T)
        (Algebra.TensorProduct.insertBaseChangeLeft k L A T
          (Algebra.TensorProduct.map (.id k A) s x))) =
    Algebra.TensorProduct.map (.id k B) s
      ((Algebra.TensorProduct.insertBaseChangeLeft k L B T).symm
        (Algebra.TensorProduct.map f (.id L T)
          (Algebra.TensorProduct.insertBaseChangeLeft k L A T x))) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.insertBaseChangeLeft_tmul, AlgHom.scalarConj_tmul, one_smul]
    generalize f (1 ⊗ₜ[k] a) = y
    induction y using TensorProduct.inductionOn with
    | tmul l b => simp [ScalarAut.smul_tmul, hs]
    | add x y hx hy =>
      simp only [ScalarAut.smul_add_tensor, TensorProduct.add_tmul, map_add, hx, hy]

end Tensor

section Galois

variable {k L A B : Type u} [CommRing k] [CommRing L] [Algebra k L]
  [Ring A] [Algebra k A] [Module.Finite k A] [Module.Free k A]
  [Ring B] [Algebra k B] [Module.Finite k B] [Module.Free k B]

/-! ### Points over the extension -/

variable (k L A) in
/-- The points over `L` of the affine group of units of `A` are the units of `L ⊗[k] A`. -/
def galoisPointsMulEquiv : GaloisPoints k (coordinateHopfAlgebra k A) L ≃* (L ⊗[k] A)ˣ :=
  (GaloisPoints.equiv k (coordinateHopfAlgebra k A) L).symm.trans <|
    (pointsMulEquiv k A L).trans <|
      Units.mapEquiv (Algebra.TensorProduct.comm k A L).toMulEquiv

/-- The unit of `L ⊗[k] A` of a point is that of `TauCeti.UnitGroup.pointsMulEquiv` with the
factors exchanged. -/
theorem coe_galoisPointsMulEquiv (g : GaloisPoints k (coordinateHopfAlgebra k A) L) :
    (galoisPointsMulEquiv k L A g : L ⊗[k] A) = Algebra.TensorProduct.comm k A L
      (pointsMulEquiv k A L ((GaloisPoints.equiv k _ L).symm g) : (A ⊗[k] L)ˣ) :=
  (rfl)

/-- The Galois action on the points over `L` is the action on the first factor of `L ⊗[k] A`. -/
@[simp]
theorem coe_galoisPointsMulEquiv_smul (σ : L ≃ₐ[k] L)
    (g : GaloisPoints k (coordinateHopfAlgebra k A) L) :
    (galoisPointsMulEquiv k L A (σ • g) : L ⊗[k] A) =
      σ • (galoisPointsMulEquiv k L A g : L ⊗[k] A) := by
  rw [coe_galoisPointsMulEquiv, coe_galoisPointsMulEquiv, equiv_symm_smul, pointsMulEquiv_mapValue,
    Units.coe_map, MonoidHom.coe_ofClass]
  induction ((pointsMulEquiv k A L ((GaloisPoints.equiv k _ L).symm g) : (A ⊗[k] L)ˣ) :
    A ⊗[k] L) using TensorProduct.inductionOn with
  | tmul a l => simp [ScalarAut.smul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, ScalarAut.smul_add_tensor]

/-- For `T = L` the units of `(L ⊗[k] A) ⊗[L] L` are those of `L ⊗[k] A`. -/
private theorem baseChangeMulEquiv_pointsMulEquiv
    (g : GaloisPoints k (coordinateHopfAlgebra k A) L) :
    baseChangeMulEquiv k L A L (pointsMulEquiv k A L ((GaloisPoints.equiv k _ L).symm g)) =
      Units.mapEquiv (Algebra.TensorProduct.rid L L (L ⊗[k] A)).symm.toMulEquiv
        (galoisPointsMulEquiv k L A g) := by
  ext1
  rw [coe_baseChangeMulEquiv, Units.coe_mapEquiv, coe_galoisPointsMulEquiv]
  generalize ((pointsMulEquiv k A L ((GaloisPoints.equiv k _ L).symm g) : (A ⊗[k] L)ˣ) :
    A ⊗[k] L) = x
  -- `rid` is the coercion of an algebra equivalence whose inverse is `x ↦ x ⊗ₜ 1` by definition.
  suffices h : Algebra.TensorProduct.insertBaseChangeLeft k L A L x =
      Algebra.TensorProduct.comm k A L x ⊗ₜ 1 from h
  induction x using TensorProduct.inductionOn with
  | tmul a l => rw [← AlgEquiv.eq_symm_apply]; simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- The point of the extended group defined by the point `g` of a unit `u` of `L ⊗[k] A` corresponds
to the point of the unit group of `L ⊗[k] A` defined by `u`. -/
private theorem baseChangeEquiv_galoisPointsMulEquiv_symm (u : (L ⊗[k] A)ˣ) :
    GaloisPoints.baseChangeEquiv k L (coordinateHopfAlgebra k A)
        ((galoisPointsMulEquiv k L A).symm u) =
      BialgHom.mapDomain (coordinateHopfAlgebraBaseChangeIso k L A).hom.hom
        ((basePointsMulEquiv L (L ⊗[k] A)).symm u) := by
  rw [← MulEquiv.eq_symm_apply, MulEquiv.symm_apply_eq]
  refine (Units.mapEquiv
    (Algebra.TensorProduct.rid L L (L ⊗[k] A)).symm.toMulEquiv).injective ?_
  rw [← baseChangeMulEquiv_pointsMulEquiv, baseChangeEquiv_symm_apply, MulEquiv.symm_apply_apply,
    BialgHom.mapDomain_apply, ← pointsMulEquiv_basePointsMulEquiv_symm]
  exact (pointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom _).symm

/-- **The effect of `mapBaseChange f` on points over `L`**: it sends the unit `u` of `L ⊗[k] A` to
`f u`. -/
@[simp]
theorem galoisPointsMulEquiv_mapOver_mapBaseChange (f : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (g : GaloisPoints k (coordinateHopfAlgebra k A) L) :
    galoisPointsMulEquiv k L B (mapOver (mapBaseChange f) g) =
      Units.map (f : L ⊗[k] A →* L ⊗[k] B) (galoisPointsMulEquiv k L A g) := by
  refine (Units.mapEquiv
    (Algebra.TensorProduct.rid L L (L ⊗[k] B)).symm.toMulEquiv).injective ?_
  have hg : (GaloisPoints.equiv k _ L).symm (mapOver (mapBaseChange f) g) =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm
        (toConv ((GaloisPoints.baseChangeEquiv k L _ g).ofConv.comp
          (mapBaseChange f).hom.toAlgHom)) := by
    apply WithConv.ext
    ext a
    simp
  rw [← baseChangeMulEquiv_pointsMulEquiv, hg, pointsMulEquiv_comp_mapBaseChange,
    baseChangeEquiv_apply, MulEquiv.symm_apply_apply, baseChangeMulEquiv_pointsMulEquiv]
  ext1
  -- As above, the inverse of `rid` is `x ↦ x ⊗ₜ 1` by definition.
  exact Algebra.TensorProduct.map_tmul f (.id L L) _ _

/-! ### Galois equivariance -/

/-- The unit of `B ⊗[k] (L ⊗[k] O(A))` that determines a homomorphism over `L` from the unit group
of `A` to that of `B`, where `O(A)` is the coordinate ring of the unit group of `A`. -/
private def unitOfHom (φ : L ⊗[k] coordinateHopfAlgebra k B →ₐc[L]
      L ⊗[k] coordinateHopfAlgebra k A) :
    (B ⊗[k] (L ⊗[k] coordinateHopfAlgebra k A))ˣ :=
  pointsMulEquiv k B (L ⊗[k] coordinateHopfAlgebra k A)
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm (toConv φ.toAlgHom))

private theorem unitOfHom_injective :
    Function.Injective (unitOfHom (k := k) (L := L) (A := A) (B := B)) := fun _ _ h ↦
  BialgHom.coe_toAlgHom_injective <| toConv_injective <|
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm.injective <|
      (pointsMulEquiv k B _).injective h

/-- Conjugating a homomorphism by `σ` applies `σ` to its unit. -/
private theorem coe_unitOfHom_scalarConj (σ : L ≃ₐ[k] L)
    (φ : L ⊗[k] coordinateHopfAlgebra k B →ₐc[L] L ⊗[k] coordinateHopfAlgebra k A) :
    (unitOfHom (φ.scalarConj σ) : B ⊗[k] (L ⊗[k] coordinateHopfAlgebra k A)) =
      Algebra.TensorProduct.map (.id k B)
        (Algebra.TensorProduct.map σ.toAlgHom (.id k (coordinateHopfAlgebra k A)))
        (unitOfHom φ) := by
  have h : (AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm
      (toConv (φ.scalarConj σ).toAlgHom) =
      AlgHom.mapValue (H := coordinateHopfAlgebra k B)
        (Algebra.TensorProduct.map σ.toAlgHom (.id k (coordinateHopfAlgebra k A)))
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm (toConv φ.toAlgHom)) := by
    apply WithConv.ext
    ext a
    simp [← ScalarAut.algebraTensorProductMap_eq_smul]
  rw [unitOfHom, h, pointsMulEquiv_mapValue, unitOfHom, Units.coe_map, MonoidHom.coe_ofClass]

/-- The unit of `mapBaseChange f` is the image under `f` of the unit of the identity. -/
private theorem coe_unitOfHom_mapBaseChange (f : L ⊗[k] A →ₐ[L] L ⊗[k] B) :
    (unitOfHom (mapBaseChange f).hom : B ⊗[k] (L ⊗[k] coordinateHopfAlgebra k A)) =
      (Algebra.TensorProduct.insertBaseChangeLeft k L B _).symm
        (Algebra.TensorProduct.map f (.id L _)
          (Algebra.TensorProduct.insertBaseChangeLeft k L A _
            (unitOfHom (BialgHom.id L (L ⊗[k] coordinateHopfAlgebra k A))))) := by
  rw [AlgEquiv.eq_symm_apply]
  have h := congrArg Units.val (pointsMulEquiv_comp_mapBaseChange f
    (toConv (AlgHom.id L (L ⊗[k] coordinateHopfAlgebra k A))))
  rw [ofConv_toConv, AlgHom.id_comp] at h
  simpa [unitOfHom] using h

/-- **Galois equivariance**: the conjugate by `σ` of the homomorphism of unit groups of `f` is the
homomorphism of unit groups of the conjugate of `f` by `σ`. -/
theorem scalarConj_mapBaseChange (σ : L ≃ₐ[k] L) (f : L ⊗[k] A →ₐ[L] L ⊗[k] B) :
    (mapBaseChange f).hom.scalarConj σ = (mapBaseChange (f.scalarConj σ)).hom := by
  apply unitOfHom_injective
  ext1
  have hid := coe_unitOfHom_scalarConj (B := A) σ
    (BialgHom.id L (L ⊗[k] coordinateHopfAlgebra k A))
  rw [AlgEquiv.scalarConj_bialgHom_id] at hid
  rw [coe_unitOfHom_scalarConj, coe_unitOfHom_mapBaseChange, coe_unitOfHom_mapBaseChange,
    ← insertBaseChangeLeft_symm_map_scalarConj σ f _ fun l t ↦ ?_, ← hid]
  simp only [ScalarAut.algebraTensorProductMap_eq_smul, ScalarAut.smul_smulₛₗ]

/-! ### Inner twists -/

/-- If an endomorphism `f` of `L ⊗[k] A` is conjugation by the unit `u`, then the endomorphism over
`L` of the unit group of `A` induced by `f` is `Ad(u)`. -/
theorem mapBaseChange_eq_conjIso_hom {f : L ⊗[k] A →ₐ[L] L ⊗[k] A} {u : (L ⊗[k] A)ˣ}
    (h : ∀ a, f a = u * a * (u⁻¹ : (L ⊗[k] A)ˣ)) :
    mapBaseChange f = (conjIso ((galoisPointsMulEquiv k L A).symm u)).hom := by
  have hn := (coordinateHopfAlgebraBaseChangeIso k L A).hom.innerConjugationIso_hom_comp
    ((basePointsMulEquiv L (L ⊗[k] A)).symm u)
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hn
  rw [mapBaseChange_def, map_eq_innerConjugationIso_hom h, conjIso_def,
    baseChangeEquiv_galoisPointsMulEquiv_symm, BialgHom.mapDomain_apply, ← Category.assoc,
    Iso.comp_inv_eq]
  exact hn.symm

/-- **The cocycle of a form of an algebra.** Let `e : L ⊗[k] A ≃ L ⊗[k] B` be an isomorphism over
`L`, and let `ψ` be the isomorphism over `L` that it induces between the unit groups of `A` and `B`.
If `σ(e) = e ∘ Ad(u)` for a unit `u` of `L ⊗[k] A`, then `σ(ψ) = ψ ∘ Ad(u)`. The conclusion is in
coordinates. -/
theorem scalarConj_mapBaseChangeIso_hom {σ : L ≃ₐ[k] L} {e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B}
    {u : (L ⊗[k] A)ˣ}
    (h : ∀ a, e.toAlgHom.scalarConj σ a = e (u * a * (u⁻¹ : (L ⊗[k] A)ˣ))) :
    (mapBaseChangeIso e).hom.hom.scalarConj σ = ((mapBaseChangeIso e).hom ≫
      (conjIso ((galoisPointsMulEquiv k L A).symm u)).hom).hom := by
  have hf : e.toAlgHom.scalarConj σ =
      e.toAlgHom.comp (e.symm.toAlgHom.comp (e.toAlgHom.scalarConj σ)) := by
    ext; simp
  rw [mapBaseChangeIso_hom, scalarConj_mapBaseChange, hf, mapBaseChange_comp,
    mapBaseChange_eq_conjIso_hom (u := u) fun a ↦ by simp [h]]

end Galois

section Field

variable {k L A B : Type u} [Field k] [Field L] [Algebra k L]
  [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]

/-- **Unit groups of forms of a central simple algebra are inner forms.** Let `A` be a central
simple algebra over a field `k`, and let `e : L ⊗[k] A ≃ L ⊗[k] B` be an isomorphism over a field
extension `L` of `k`. Then the isomorphism `ψ` over `L` that `e` induces between the unit groups of
`A` and `B` is an inner twist: for every `σ ∈ Aut(L/k)` there is a point `g` over `L` of the unit
group of `A` with `σ(ψ) = ψ ∘ Ad(g)`. The conclusion is in coordinates. -/
theorem exists_scalarConj_mapBaseChangeIso_hom_eq [Algebra.IsCentral k A] [IsSimpleRing A]
    (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (σ : L ≃ₐ[k] L) :
    ∃ g : GaloisPoints k (coordinateHopfAlgebra k A) L,
      (mapBaseChangeIso e).hom.hom.scalarConj σ =
        ((mapBaseChangeIso e).hom ≫ (conjIso g).hom).hom := by
  obtain ⟨u, hu⟩ := skolemNoether L (AlgHom.id L (L ⊗[k] A))
    (e.symm.toAlgHom.comp (e.toAlgHom.scalarConj σ))
  exact ⟨_, scalarConj_mapBaseChangeIso_hom (u := u) fun a ↦ e.symm_apply_eq.1 (hu a)⟩

/-- **The unit group of a form of the matrix algebra is an inner form of `GLₙ`.** If
`L ⊗[k] A ≃ Mₙ(L)`, then there is an isomorphism `ψ` over `L` from `GLₙ` to the unit group of `A`
such that for every `σ ∈ Aut(L/k)` there is `g ∈ GLₙ(L)` with `σ(ψ) = ψ ∘ Ad(g)`. The conclusion is
in coordinates. -/
theorem exists_iso_generalLinear_of_algEquiv_matrix {n : ℕ}
    (e : L ⊗[k] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k A) ≅
        baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k n),
      ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k n) L,
        ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom := by
  let f : L ⊗[k] Matrix (Fin n) (Fin n) k ≃ₐ[L] L ⊗[k] A :=
    (Algebra.matrixBaseChangeAlgEquiv k L (Fin n)).trans e.symm
  suffices h : ∀ σ : L ≃ₐ[k] L,
      ∃ g : GaloisPoints k (coordinateHopfAlgebra k (Matrix (Fin n) (Fin n) k)) L,
        (mapBaseChangeIso f).hom.hom.scalarConj σ =
          ((mapBaseChangeIso f).hom ≫ (conjIso g).hom).hom from
    ⟨mapBaseChangeIso f ≪≫ (baseChangeFunctor (K := L)).mapIso (coordinateHopfAlgebraMatrixIso k n),
      fun σ ↦ (h σ).elim fun _ hg ↦ ⟨_, scalarConj_trans_mapIso hg _⟩⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · have := e.toEquiv.subsingleton
    exact fun σ ↦ ⟨_, scalarConj_mapBaseChangeIso_hom (u := 1) fun _ ↦ Subsingleton.elim _ _⟩
  · have : Nonempty (Fin n) := ⟨0, hn⟩
    exact exists_scalarConj_mapBaseChangeIso_hom_eq f

/-- **The unit group of an algebra split by `L` is an inner form of `GLₙ` over `L`**, where `n` is
the degree of the algebra. -/
theorem exists_iso_generalLinear_of_isSplittingField (h : Algebra.IsSplittingField k A L) :
    ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k A) ≅
        baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)),
      ∀ σ : L ≃ₐ[k] L,
        ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom :=
  (h.nonempty_algEquiv_matrix_deg k A L).elim exists_iso_generalLinear_of_algEquiv_matrix

variable (k A) in
/-- **The unit group of a central simple algebra `A` of degree `n` is an inner form of `GLₙ`**:
there are a finite Galois extension `L` of `k` and an isomorphism `ψ` over `L` from `GLₙ` to the
unit group of `A` such that for every `σ ∈ Gal(L/k)` there is `g ∈ GLₙ(L)` with
`σ(ψ) = ψ ∘ Ad(g)`. -/
theorem exists_isGalois_iso_generalLinear [Algebra.IsCentral k A] [IsSimpleRing A] :
    ∃ L : IntermediateField k (SeparableClosure k), FiniteDimensional k L ∧ IsGalois k L ∧
      ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k A) ≅
          baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)),
        ∀ σ : L ≃ₐ[k] L,
          ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)) L,
            ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom := by
  obtain ⟨L, hfin, hgal, hL⟩ := Algebra.exists_finiteGalois_splittingField k A
  exact ⟨L, hfin, hgal, exists_iso_generalLinear_of_isSplittingField hL⟩

open Quaternion

/-- **The unit group of a quaternion algebra is an inner form of `GL₂`.** The quaternion algebra is
assumed central simple; it can be a division algebra or a matrix algebra. For a symbol `ℍ[k,a,b]`
with `a` and `b` units and `2` invertible in `k`, instance search finds both assumptions in a file
that also imports `TauCeti.Algebra.Quaternion.CentralSimple`. -/
theorem exists_isGalois_iso_generalLinear_two_quaternion {a b c : k}
    [Algebra.IsCentral k ℍ[k,a,b,c]] [IsSimpleRing ℍ[k,a,b,c]] :
    ∃ L : IntermediateField k (SeparableClosure k), FiniteDimensional k L ∧ IsGalois k L ∧
      ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k ℍ[k,a,b,c]) ≅
          baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k 2),
        ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k 2) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom := by
  have hdeg : Algebra.deg k ℍ[k,a,b,c] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)
  exact hdeg ▸ exists_isGalois_iso_generalLinear k ℍ[k,a,b,c]

/-- **The unit group of a quaternion division algebra is an inner form of `GL₂` that is not
quasi-split**, over a field of characteristic zero. There are a finite Galois extension `L` of `k`
and an isomorphism `ψ` over `L` from `GL₂` to the unit group such that for every `σ ∈ Gal(L/k)`
there is `g ∈ GL₂(L)` with `σ(ψ) = ψ ∘ Ad(g)`, but the unit group has no Borel subgroup over `k`. -/
theorem exists_isGalois_iso_generalLinear_two_and_not_isBorel_quaternion [CharZero k] {a b c : k}
    [IsDomain ℍ[k,a,b,c]] :
    (∃ L : IntermediateField k (SeparableClosure k), FiniteDimensional k L ∧ IsGalois k L ∧
      ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k ℍ[k,a,b,c]) ≅
          baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k 2),
        ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k 2) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom) ∧
    ∀ I : HopfIdeal k (coordinateHopfAlgebra k ℍ[k,a,b,c]),
      ¬ I.IsBorel k (coordinateHopfAlgebra k ℍ[k,a,b,c]) := by
  -- The generator `j` is nonzero with `j ^ 2 = c`.
  have hc : c ≠ 0 := by
    rintro rfl
    have hj : (⟨0, 0, 1, 0⟩ : ℍ[k,a,b,0]) * ⟨0, 0, 1, 0⟩ = 0 := by ext <;> simp
    simpa using congrArg QuaternionAlgebra.imJ (mul_self_eq_zero.1 hj)
  have : Algebra.IsCentral k ℍ[k,a,b,c] :=
    TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero (.inl hc)
  have : IsSimpleRing ℍ[k,a,b,c] :=
    let := divisionRingOfFiniteDimensional k ℍ[k,a,b,c]
    inferInstance
  exact ⟨exists_isGalois_iso_generalLinear_two_quaternion, not_isBorel_quaternion⟩

end Field

end TauCeti.UnitGroup
