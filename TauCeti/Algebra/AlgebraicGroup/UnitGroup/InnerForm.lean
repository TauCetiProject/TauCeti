/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.GeneralLinear
public import TauCeti.Algebra.CentralSimple.Splitting
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Central.BaseChange
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.ReducedTrace
import TauCeti.Algebra.CentralSimple.SkolemNoether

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
point `g` of `GL₁(A)` over `L`. If `L/k` is Galois, this says that `GL₁(B)` is an inner form of
`GL₁(A)`. A central simple algebra `B` of degree `n` is split by a finite Galois extension, so for
`A = Mₙ(k)` its unit group is an inner form of `GLₙ`
(`TauCeti.UnitGroup.exists_isGalois_iso_generalLinear`). For example, the unit group of a central
simple quaternion algebra is an inner form of `GL₂`.

The relation `σ(ψ) = ψ ∘ Ad(g)` is stated in coordinates, which reverses the order of composition,
in the form that `TauCeti.GaloisPoints.mapOver_inv_smul` uses.

## Main declarations

* `TauCeti.UnitGroup.galoisPointsMulEquiv`: the points of `GL₁(A)` over `L` are the units of
  `L ⊗[k] A`, compatibly with the Galois actions.
* `TauCeti.UnitGroup.scalarConj_mapBaseChange`: Galois equivariance.
* `TauCeti.UnitGroup.scalarConj_mapBaseChangeIso_hom`: if `σ(e) = e ∘ Ad(u)`, then
  `σ(ψ) = ψ ∘ Ad(u)`.
* `TauCeti.UnitGroup.exists_scalarConj_mapBaseChangeIso_hom_eq`: for `A` central simple there is
  such a `u` for every `σ`.
* `TauCeti.UnitGroup.exists_iso_generalLinear_of_algEquiv_matrix`,
  `TauCeti.UnitGroup.exists_iso_generalLinear_of_isSplittingField`: the case `A = Mₙ(k)`, for an
  algebra `B` split by `L`.
* `TauCeti.UnitGroup.exists_isInnerTwist_generalLinear`: the unit group of a central simple algebra
  of degree `n` is an inner twist of `GLₙ`, through an isomorphism over an algebraic closure.
* `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear`: the unit group of a central simple algebra
  of degree `n` is an inner form of `GLₙ`.
* `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear_two_quaternion`: the unit group of a central
  simple quaternion algebra is an inner form of `GL₂`.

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
    Units.coe_map, MonoidHom.coe_ofClass, Algebra.TensorProduct.comm_comp_map_apply,
    ScalarAut.algebraTensorProductMap_eq_smul]

/-- The point of `GL₁(A)` over `L` defined by a unit `u` of `A` is the unit `1 ⊗ u`. -/
@[simp]
theorem coe_galoisPointsMulEquiv_ofRational (x : WithConv (coordinateHopfAlgebra k A →ₐ[k] k)) :
    (galoisPointsMulEquiv k L A (ofRational k _ L x) : L ⊗[k] A) =
      1 ⊗ₜ (basePointsMulEquiv k A x : A) := by
  obtain ⟨u, rfl⟩ := (basePointsMulEquiv k A).symm.surjective x
  rw [coe_galoisPointsMulEquiv, ofRational_apply, MulEquiv.symm_apply_apply,
    pointsMulEquiv_mapValue, pointsMulEquiv_basePointsMulEquiv_symm, MulEquiv.apply_symm_apply]
  simp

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
  have hrid (y : L ⊗[k] A) :
      (Algebra.TensorProduct.rid L L (L ⊗[k] A)).symm.toMulEquiv y = y ⊗ₜ 1 := by simp
  rw [hrid]
  induction x using TensorProduct.inductionOn with
  | tmul a l => rw [← AlgEquiv.eq_symm_apply]; simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- The point of the extended group defined by the point `g` of a unit `u` of `L ⊗[k] A` corresponds
to the point of the unit group of `L ⊗[k] A` defined by `u`. -/
theorem baseChangeEquiv_galoisPointsMulEquiv_symm (u : (L ⊗[k] A)ˣ) :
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
  simp

/-- **The effect of `map f` on points over `L`**: it sends the unit `u` of `L ⊗[k] A` to
`(id ⊗ f) u`. -/
@[simp]
theorem galoisPointsMulEquiv_map (f : A →ₐ[k] B)
    (g : GaloisPoints k (coordinateHopfAlgebra k A) L) :
    galoisPointsMulEquiv k L B (GaloisPoints.map L (map f).hom g) =
      Units.map (Algebra.TensorProduct.map (.id L L) f : L ⊗[k] A →* L ⊗[k] B)
        (galoisPointsMulEquiv k L A g) := by
  rw [← mapOver_baseChangeMap, ← mapBaseChange_tensorProductMap,
    galoisPointsMulEquiv_mapOver_mapBaseChange]

/-! ### Galois equivariance -/

/-- The unit of `B ⊗[k] (L ⊗[k] O(A))` that determines a homomorphism over `L` from the unit group
of `A` to that of `B`, where `O(A)` is the coordinate ring of the unit group of `A`. -/
private def unitOfHom (φ : L ⊗[k] coordinateHopfAlgebra k B →ₐc[L]
      L ⊗[k] coordinateHopfAlgebra k A) :
    (B ⊗[k] (L ⊗[k] coordinateHopfAlgebra k A))ˣ :=
  pointsMulEquiv k B (L ⊗[k] coordinateHopfAlgebra k A)
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := L)).symm (toConv φ.toAlgHom))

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
  simpa [unitOfHom] using congrArg Units.val (pointsMulEquiv_mapBaseChange_hom f)

/-- **Galois equivariance**: the conjugate by `σ` of the homomorphism of unit groups of `f` is the
homomorphism of unit groups of the conjugate of `f` by `σ`. -/
@[simp]
theorem scalarConj_mapBaseChange (σ : L ≃ₐ[k] L) (f : L ⊗[k] A →ₐ[L] L ⊗[k] B) :
    (mapBaseChange f).hom.scalarConj σ = (mapBaseChange (f.scalarConj σ)).hom := by
  apply baseChange_bialgHom_ext
  rw [← unitOfHom, ← unitOfHom]
  ext1
  have hid := coe_unitOfHom_scalarConj (B := A) σ
    (BialgHom.id L (L ⊗[k] coordinateHopfAlgebra k A))
  rw [AlgEquiv.scalarConj_bialgHom_id] at hid
  have hs (l : L) (t : L ⊗[k] coordinateHopfAlgebra k A) :
      Algebra.TensorProduct.map σ.toAlgHom (.id k _) (l • t) =
        σ l • Algebra.TensorProduct.map σ.toAlgHom (.id k _) t := by
    simp only [ScalarAut.algebraTensorProductMap_eq_smul, ScalarAut.smul_smulₛₗ]
  rw [coe_unitOfHom_scalarConj, coe_unitOfHom_mapBaseChange, coe_unitOfHom_mapBaseChange,
    ← Algebra.TensorProduct.insertBaseChangeLeft_symm_map_scalarConj σ f _ hs, ← hid]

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

/-- **Unit groups of forms of a central simple algebra.** Let `A` be a central simple algebra over a
field `k`, and let `e : L ⊗[k] A ≃ L ⊗[k] B` be an isomorphism over a field extension `L` of `k`.
Let `ψ` be the isomorphism over `L` that `e` induces between the unit groups of `A` and `B`. Then
for every `σ ∈ Aut(L/k)` there is a point `g` over `L` of the unit group of `A` with
`σ(ψ) = ψ ∘ Ad(g)`. The conclusion is in coordinates. If `L/k` is Galois, it says that the unit
group of `B` is an inner form of that of `A`. -/
theorem exists_scalarConj_mapBaseChangeIso_hom_eq [Algebra.IsCentral k A] [IsSimpleRing A]
    (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (σ : L ≃ₐ[k] L) :
    ∃ g : GaloisPoints k (coordinateHopfAlgebra k A) L,
      (mapBaseChangeIso e).hom.hom.scalarConj σ =
        ((mapBaseChangeIso e).hom ≫ (conjIso g).hom).hom := by
  obtain ⟨u, hu⟩ := skolemNoether L (AlgHom.id L (L ⊗[k] A))
    (e.symm.toAlgHom.comp (e.toAlgHom.scalarConj σ))
  exact ⟨_, scalarConj_mapBaseChangeIso_hom (u := u) fun a ↦ e.symm_apply_eq.1 <| by
    simpa only [AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.toAlgHom_apply] using hu a⟩

/-- **The unit group of a form of the matrix algebra.** If `L ⊗[k] A ≃ Mₙ(L)`, then there is an
isomorphism `ψ` over `L` from `GLₙ` to the unit group of `A` such that for every `σ ∈ Aut(L/k)`
there is `g ∈ GLₙ(L)` with `σ(ψ) = ψ ∘ Ad(g)`. The conclusion is in coordinates. If `L/k` is Galois,
it says that the unit group of `A` is an inner form of `GLₙ`. -/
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

/-- **The unit group of an algebra split by `L`.** If `L` splits the algebra `A` of degree `n`, then
there is an isomorphism `ψ` over `L` from `GLₙ` to the unit group of `A` such that for every
`σ ∈ Aut(L/k)` there is `g ∈ GLₙ(L)` with `σ(ψ) = ψ ∘ Ad(g)`. The conclusion is in coordinates. If
`L/k` is Galois, it says that the unit group of `A` is an inner form of `GLₙ`. -/
theorem exists_iso_generalLinear_of_isSplittingField (h : Algebra.IsSplittingField k A L) :
    ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k A) ≅
        baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)),
      ∀ σ : L ≃ₐ[k] L,
        ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k (Algebra.deg k A)) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom :=
  (h.nonempty_algEquiv_matrix_deg k A L).elim exists_iso_generalLinear_of_algEquiv_matrix

/-- **The unit group of a central simple algebra `A` of degree `n` is an inner twist of `GLₙ`**,
through an isomorphism over an algebraic closure. -/
theorem exists_isInnerTwist_generalLinear [Algebra.IsCentral k A] [IsSimpleRing A] {n : ℕ}
    (hn : Algebra.deg k A = n) :
    ∃ e : baseChange (K := AlgebraicClosure k) (coordinateHopfAlgebra k A) ≅
      baseChange (K := AlgebraicClosure k) (GeneralLinear.coordinateHopfAlgebra k n),
      IsInnerTwist e := by
  subst hn
  obtain ⟨e, he⟩ := exists_iso_generalLinear_of_isSplittingField
    (Algebra.isSplittingField_of_isSepClosed k A (AlgebraicClosure k))
  exact ⟨e, isInnerTwist_iff.mpr he⟩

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
assumed central simple; it can be a division algebra or a matrix algebra.

The file `TauCeti.Algebra.Quaternion.CentralSimple` proves both assumptions in two cases. For a
symbol `ℍ[k,a,b]` with `a` and `b` units and `2` invertible in `k` they are instances. For a
division algebra they are `TauCeti.QuaternionAlgebra.isCentral_of_isDomain`, if `2 ≠ 0` in `k`, and
`TauCeti.QuaternionAlgebra.isSimpleRing_of_isDomain`. In characteristic zero the unit group of a
quaternion division algebra is not quasi-split, by `TauCeti.UnitGroup.not_isBorel_quaternion`, so
it is an inner form of `GL₂` that is not quasi-split. -/
theorem exists_isGalois_iso_generalLinear_two_quaternion {a b c : k}
    [Algebra.IsCentral k ℍ[k,a,b,c]] [IsSimpleRing ℍ[k,a,b,c]] :
    ∃ L : IntermediateField k (SeparableClosure k), FiniteDimensional k L ∧ IsGalois k L ∧
      ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k ℍ[k,a,b,c]) ≅
          baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k 2),
        ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k 2) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom := by
  exact Algebra.deg_quaternionAlgebra (K := k) (c₁ := a) (c₂ := b) (c₃ := c) ▸
    exists_isGalois_iso_generalLinear k ℍ[k,a,b,c]

end Field

end TauCeti.UnitGroup
