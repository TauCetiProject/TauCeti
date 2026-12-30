/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Selmer.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety.Points
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.BaseChangeTower

/-!
# Selmer and Shafarevich–Tate groups of an elliptic curve and of its abelian variety

Let `W` be an elliptic Weierstrass curve over a field `K`. Its Galois cohomology is defined with
points given by coordinates, that of the abelian variety `W.toAbelianVariety` with morphisms of
schemes. The two Galois modules are isomorphic, compatibly with extension of `K`, so the
isomorphism on `H¹` identifies the Shafarevich–Tate groups for every family of extensions of `K`,
and the `m`-Selmer group of `W` with the Selmer group of the endomorphism `[m]` of
`W.toAbelianVariety`. For a number field and its completions at all places, finite and infinite,
these are `Sha(E/K)` and `Sel_m(E/K)`.

## Main definitions

* `WeierstrassCurve.toAbelianVarietyPointCoeffEquiv`: the isomorphism of the Galois modules
  `E(Kˢ)`.
* `WeierstrassCurve.toAbelianVarietyH1Equiv`: the isomorphism of `H¹(K, E)`.
* `WeierstrassCurve.toAbelianVarietyPointCoeffEquivOver` and
  `WeierstrassCurve.toAbelianVarietyH1EquivOver`: the isomorphisms of `E(Lˢ)` and of `H¹(L, E)`, for
  an extension `L` of `K`.
* `WeierstrassCurve.toAbelianVarietyShaEquiv`: the isomorphism of `Sha(E/K)` with the classical
  Tate–Shafarevich group of `W.toAbelianVariety`, over a number field.
* `WeierstrassCurve.toAbelianVarietyTorsionCoeffEquiv`: the isomorphism of the Galois modules
  `E(Kˢ)[m]`.
* `WeierstrassCurve.toAbelianVarietyTorsionH1Equiv`: the isomorphism of `H¹(K, E[m])`.
* `WeierstrassCurve.toAbelianVarietySelmerEquiv`: the isomorphism of the `m`-Selmer groups.

## Main results

* `WeierstrassCurve.pointRes_toAbelianVarietyH1Equiv`: the isomorphisms on `H¹` commute with
  restriction to an extension of `K`.
* `WeierstrassCurve.toAbelianVarietyH1Equiv_mem_shafarevichTateGroup_iff` and
  `WeierstrassCurve.toAbelianVarietyH1Equiv_mem_classicalSha_iff`: the Shafarevich–Tate groups
  correspond.
* `WeierstrassCurve.toAbelianVarietyTorsionH1Equiv_mem_selmerGroup_iff` and
  `WeierstrassCurve.toAbelianVarietyTorsionH1Equiv_mem_numberFieldSelmerGroup_iff`: the Selmer
  groups correspond.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-! ### The Galois modules -/

open scoped Classical in
/-- **The Galois module `E(Kˢ)` of an elliptic curve is that of its abelian variety**: a point given
by coordinates corresponds to the morphism `Spec Kˢ ⟶ projModel W` with these coordinates. -/
def toAbelianVarietyPointCoeffEquiv : W.PointCoeff ≃+ W.toAbelianVariety.PointCoeff K :=
  W.pointCoeffEquiv.symm.trans <|
    (W.toAbelianVarietyPointsEquiv (SeparableClosure K)).trans <|
      W.toAbelianVariety.pointCoeffEquiv K

open scoped Classical in
/-- `toAbelianVarietyPointCoeffEquiv` is the identification `toAbelianVarietyPointsEquiv` of the
points over `Kˢ`. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquiv_pointCoeffEquiv
    (P : (W⁄(SeparableClosure K)).toAffine.Point) :
    W.toAbelianVarietyPointCoeffEquiv (W.pointCoeffEquiv P) =
      W.toAbelianVariety.pointCoeffEquiv K
        (W.toAbelianVarietyPointsEquiv (SeparableClosure K) P) := by
  simp only [toAbelianVarietyPointCoeffEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

open scoped Classical in
/-- The inverse of `toAbelianVarietyPointCoeffEquiv` is that of `toAbelianVarietyPointsEquiv` on the
points over `Kˢ`. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquiv_symm_pointCoeffEquiv
    (Q : W.toAbelianVariety.Points (SeparableClosure K)) :
    W.toAbelianVarietyPointCoeffEquiv.symm (W.toAbelianVariety.pointCoeffEquiv K Q) =
      W.pointCoeffEquiv ((W.toAbelianVarietyPointsEquiv (SeparableClosure K)).symm Q) := by
  rw [AddEquiv.symm_apply_eq, toAbelianVarietyPointCoeffEquiv_pointCoeffEquiv,
    AddEquiv.apply_symm_apply]

/-- The identification of `E(Kˢ)` with the points of the abelian variety is Galois-equivariant. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquiv_smul (g : AbsoluteGaloisGroup K) (P : W.PointCoeff) :
    W.toAbelianVarietyPointCoeffEquiv (g • P) = g • W.toAbelianVarietyPointCoeffEquiv P := by
  classical
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rw [smul_pointCoeffEquiv, toAbelianVarietyPointCoeffEquiv_pointCoeffEquiv,
    toAbelianVarietyPointCoeffEquiv_pointCoeffEquiv, AbelianVariety.smul_pointCoeffEquiv]
  -- restricting the scalars of a `K`-algebra homomorphism to `K` does not change it
  exact congrArg _ ((Points.map_congr (fun _ ↦ AlgHom.restrictScalars_apply ..) _).trans
    (W.map_toAbelianVarietyPointsEquiv g.toAlgHom P)).symm

/-! ### The Galois modules over an extension -/

section Extension

variable (L : Type u) [Field L] [Algebra K L]

open scoped Classical in
/-- **The Galois module of the base change `W⁄L`** of an elliptic curve is that of its abelian
variety over the extension `L` of `K`. -/
def toAbelianVarietyPointCoeffEquivOver : (W⁄L).PointCoeff ≃+ W.toAbelianVariety.PointCoeff L :=
  (W⁄L).pointCoeffEquiv.symm.trans <|
    (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) ↦ V.toAffine.Point)
      (W.baseChange_baseChange (A := L) (SeparableClosure L))).trans <|
    (W.toAbelianVarietyPointsEquiv (SeparableClosure L)).trans <|
      W.toAbelianVariety.pointCoeffEquiv L

variable {L}

open scoped Classical in
/-- `toAbelianVarietyPointCoeffEquivOver` is the identification `toAbelianVarietyPointsEquiv` of the
points over `Lˢ`, after the points of `(W⁄L)⁄Lˢ` are read as points of `W⁄Lˢ`. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquivOver_pointCoeffEquiv
    (P : ((W⁄L)⁄(SeparableClosure L)).toAffine.Point) :
    W.toAbelianVarietyPointCoeffEquivOver L ((W⁄L).pointCoeffEquiv P) =
      W.toAbelianVariety.pointCoeffEquiv L (W.toAbelianVarietyPointsEquiv (SeparableClosure L)
        (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) ↦ V.toAffine.Point)
          (W.baseChange_baseChange (A := L) (SeparableClosure L)) P)) := by
  simp only [toAbelianVarietyPointCoeffEquivOver, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

/-- The identification of `E(Lˢ)` with the points of the abelian variety is Galois-equivariant. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquivOver_smul (g : AbsoluteGaloisGroup L)
    (P : (W⁄L).PointCoeff) :
    W.toAbelianVarietyPointCoeffEquivOver L (g • P) =
      g • W.toAbelianVarietyPointCoeffEquivOver L P := by
  classical
  obtain ⟨P, rfl⟩ := (W⁄L).pointCoeffEquiv.surjective P
  rw [smul_pointCoeffEquiv, toAbelianVarietyPointCoeffEquivOver_pointCoeffEquiv,
    toAbelianVarietyPointCoeffEquivOver_pointCoeffEquiv, AbelianVariety.smul_pointCoeffEquiv,
    map_toAbelianVarietyPointsEquiv]
  exact congrArg _ (congrArg _ (Affine.Point.cast_baseChange_baseChange_map W g.toAlgHom P))

/-- The identifications of Galois modules commute with extension of the field. -/
@[simp]
theorem toAbelianVarietyPointCoeffEquivOver_pointCoeffBaseChange
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (P : W.PointCoeff) :
    W.toAbelianVarietyPointCoeffEquivOver L (W.pointCoeffBaseChange τ P) =
      W.toAbelianVariety.pointCoeffBaseChange τ (W.toAbelianVarietyPointCoeffEquiv P) := by
  classical
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rw [pointCoeffBaseChange_pointCoeffEquiv, toAbelianVarietyPointCoeffEquivOver_pointCoeffEquiv,
    toAbelianVarietyPointCoeffEquiv_pointCoeffEquiv,
    AbelianVariety.pointCoeffBaseChange_pointCoeffEquiv]
  -- restricting the scalars of a `K`-algebra homomorphism to `K` does not change it
  refine congrArg _ (Eq.trans (congrArg _ ?_)
    ((Points.map_congr (fun _ ↦ AlgHom.restrictScalars_apply ..) _).trans
      (W.map_toAbelianVarietyPointsEquiv τ P)).symm)
  exact (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) ↦ V.toAffine.Point)
    (W.baseChange_baseChange (A := L) (SeparableClosure L))).apply_symm_apply _

end Extension

/-! ### First cohomology and the Shafarevich–Tate group -/

/-- **`H¹(K, E)` of an elliptic curve is that of its abelian variety.** -/
def toAbelianVarietyH1Equiv : H1 (AbsoluteGaloisGroup K) W.PointCoeff ≃+
    H1 (AbsoluteGaloisGroup K) (W.toAbelianVariety.PointCoeff K) :=
  explicitCoeff1Equiv _ _ W.toAbelianVarietyPointCoeffEquiv continuous_of_discreteTopology
    continuous_of_discreteTopology W.toAbelianVarietyPointCoeffEquiv_smul

/-- `toAbelianVarietyH1Equiv` is induced by `toAbelianVarietyPointCoeffEquiv`. -/
theorem toAbelianVarietyH1Equiv_apply (x : H1 (AbsoluteGaloisGroup K) W.PointCoeff) :
    W.toAbelianVarietyH1Equiv x = explicitCoeff1 _ _
      { W.toAbelianVarietyPointCoeffEquiv.toAddMonoidHom with
        map_smul' := W.toAbelianVarietyPointCoeffEquiv_smul } continuous_of_discreteTopology x :=
  explicitCoeff1Equiv_apply ..

section Extension

variable {L : Type u} [Field L] [Algebra K L]

variable (L) in
/-- **`H¹(L, E)` of an elliptic curve over `K` is that of its abelian variety**, for an extension
`L` of `K`. -/
def toAbelianVarietyH1EquivOver : H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff ≃+
    H1 (AbsoluteGaloisGroup L) (W.toAbelianVariety.PointCoeff L) :=
  explicitCoeff1Equiv _ _ (W.toAbelianVarietyPointCoeffEquivOver L) continuous_of_discreteTopology
    continuous_of_discreteTopology W.toAbelianVarietyPointCoeffEquivOver_smul

/-- `toAbelianVarietyH1EquivOver` is induced by `toAbelianVarietyPointCoeffEquivOver`. -/
theorem toAbelianVarietyH1EquivOver_apply (x : H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff) :
    W.toAbelianVarietyH1EquivOver L x = explicitCoeff1 _ _
      { (W.toAbelianVarietyPointCoeffEquivOver L).toAddMonoidHom with
        map_smul' := W.toAbelianVarietyPointCoeffEquivOver_smul }
      continuous_of_discreteTopology x :=
  explicitCoeff1Equiv_apply ..

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {x : H1 (AbsoluteGaloisGroup K) W.PointCoeff}

variable (x) in
/-- **The isomorphisms on `H¹` commute with restriction** to an extension `L` of `K`. -/
@[simp]
theorem pointRes_toAbelianVarietyH1Equiv :
    W.toAbelianVariety.pointRes τ (W.toAbelianVarietyH1Equiv x) =
      W.toAbelianVarietyH1EquivOver L (W.pointRes τ x) := by
  rw [AbelianVariety.pointRes_eq_explicitMap1, pointRes_eq_explicitMap1,
    toAbelianVarietyH1Equiv_apply, toAbelianVarietyH1EquivOver_apply,
    explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  refine explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ x
  · exact ContinuousMonoidHom.ext fun _ ↦ rfl
  · exact AddMonoidHom.ext fun P ↦
      (W.toAbelianVarietyPointCoeffEquivOver_pointCoeffBaseChange τ P).symm

/-- **Triviality over an extension `L` of `K` is the same** for a class of `H¹(K, E)` of an elliptic
curve and for the corresponding class of its abelian variety. -/
theorem pointRes_toAbelianVarietyH1Equiv_eq_zero_iff :
    W.toAbelianVariety.pointRes τ (W.toAbelianVarietyH1Equiv x) = 0 ↔ W.pointRes τ x = 0 := by
  rw [pointRes_toAbelianVarietyH1Equiv, EmbeddingLike.map_eq_zero_iff]

end Extension

/-- **The Shafarevich–Tate groups of an elliptic curve and of its abelian variety correspond**, for
every family of extensions `L i` of `K`. -/
theorem toAbelianVarietyH1Equiv_mem_shafarevichTateGroup_iff {I : Type*} {L : I → Type u}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
    {x : H1 (AbsoluteGaloisGroup K) W.PointCoeff} :
    W.toAbelianVarietyH1Equiv x ∈ W.toAbelianVariety.shafarevichTateGroup τ ↔
      x ∈ W.shafarevichTateGroup τ := by
  simp only [AbelianVariety.mem_shafarevichTateGroup_iff, mem_shafarevichTateGroup_iff,
    pointRes_toAbelianVarietyH1Equiv_eq_zero_iff]

/-! ### The `m`-Selmer group -/

section Selmer

variable (m : ℕ)

/-- **The Galois module `E(Kˢ)[m]` of an elliptic curve is the kernel of `[m]`** on the points of
its abelian variety over `Kˢ`. -/
def toAbelianVarietyTorsionCoeffEquiv :
    W.TorsionCoeff m ≃+ KerCoeff K (mulBy W.toAbelianVariety m) :=
  (W.toAbelianVarietyPointCoeffEquiv.torsionByCongr m).trans
    (AddEquiv.addSubgroupCongr (ker_pointCoeffMap_mulBy (m : ℤ)).symm)

variable {m} in
/-- `toAbelianVarietyTorsionCoeffEquiv` is the restriction of `toAbelianVarietyPointCoeffEquiv`. -/
@[simp]
theorem coe_toAbelianVarietyTorsionCoeffEquiv (P : W.TorsionCoeff m) :
    (W.toAbelianVarietyTorsionCoeffEquiv m P : W.toAbelianVariety.PointCoeff K) =
      W.toAbelianVarietyPointCoeffEquiv P := by
  rw [toAbelianVarietyTorsionCoeffEquiv, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
  exact AddEquiv.torsionByCongr_apply_coe _ _ _

variable {m} in
/-- The inverse of `toAbelianVarietyTorsionCoeffEquiv` is the restriction of that of
`toAbelianVarietyPointCoeffEquiv`. -/
@[simp]
theorem coe_toAbelianVarietyTorsionCoeffEquiv_symm
    (Q : KerCoeff K (mulBy W.toAbelianVariety m)) :
    ((W.toAbelianVarietyTorsionCoeffEquiv m).symm Q : W.PointCoeff) =
      W.toAbelianVarietyPointCoeffEquiv.symm Q := by
  rw [AddEquiv.eq_symm_apply, ← coe_toAbelianVarietyTorsionCoeffEquiv, AddEquiv.apply_symm_apply]

variable {m} in
/-- The identification of `E(Kˢ)[m]` with the kernel of `[m]` is Galois-equivariant. -/
@[simp]
theorem toAbelianVarietyTorsionCoeffEquiv_smul (g : AbsoluteGaloisGroup K) (P : W.TorsionCoeff m) :
    W.toAbelianVarietyTorsionCoeffEquiv m (g • P) =
      g • W.toAbelianVarietyTorsionCoeffEquiv m P :=
  Subtype.ext <| (W.coe_toAbelianVarietyTorsionCoeffEquiv (g • P)).trans <|
    (W.toAbelianVarietyPointCoeffEquiv_smul g P).trans
      (congrArg (g • ·) (W.coe_toAbelianVarietyTorsionCoeffEquiv P)).symm

/-- **`H¹(K, E[m])` of an elliptic curve is that of its abelian variety.** -/
def toAbelianVarietyTorsionH1Equiv : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) ≃+
    H1 (AbsoluteGaloisGroup K) (KerCoeff K (mulBy W.toAbelianVariety m)) :=
  explicitCoeff1Equiv _ _ (W.toAbelianVarietyTorsionCoeffEquiv m) continuous_of_discreteTopology
    continuous_of_discreteTopology W.toAbelianVarietyTorsionCoeffEquiv_smul

variable {m}

/-- `toAbelianVarietyTorsionH1Equiv` is induced by `toAbelianVarietyTorsionCoeffEquiv`. -/
theorem toAbelianVarietyTorsionH1Equiv_apply
    (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    W.toAbelianVarietyTorsionH1Equiv m x = explicitCoeff1 _ _
      { (W.toAbelianVarietyTorsionCoeffEquiv m).toAddMonoidHom with
        map_smul' := W.toAbelianVarietyTorsionCoeffEquiv_smul } continuous_of_discreteTopology x :=
  explicitCoeff1Equiv_apply ..

/-- The isomorphisms on `H¹(K, E[m])` and `H¹(K, E)` commute with the maps induced by
`E[m] → E`. -/
@[simp]
theorem explicitCoeff1_kerSubtype_toAbelianVarietyTorsionH1Equiv
    (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    explicitCoeff1 _ _ (pointCoeffMap K (mulBy W.toAbelianVariety m)).kerSubtype
        continuous_of_discreteTopology (W.toAbelianVarietyTorsionH1Equiv m x) =
      W.toAbelianVarietyH1Equiv
        (explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology x) := by
  rw [toAbelianVarietyTorsionH1Equiv_apply, toAbelianVarietyH1Equiv_apply]
  -- both sides are induced by the restriction of `W.toAbelianVarietyPointCoeffEquiv` to `E(Kˢ)[m]`
  let e : W.PointCoeff →+[AbsoluteGaloisGroup K] W.toAbelianVariety.PointCoeff K :=
    { W.toAbelianVarietyPointCoeffEquiv.toAddMonoidHom with
      map_smul' := W.toAbelianVarietyPointCoeffEquiv_smul }
  exact (explicitCoeff1_explicitCoeff1 _ _ _ _ (e.comp (W.torsionCoeffIncl m)) _ _
    continuous_of_discreteTopology
    (fun P ↦ ((pointCoeffMap K _).kerSubtype_apply (W.toAbelianVarietyTorsionCoeffEquiv m P)).trans
      ((W.coe_toAbelianVarietyTorsionCoeffEquiv P).trans
        (congrArg W.toAbelianVarietyPointCoeffEquiv (W.torsionCoeffIncl_apply P).symm))) x).trans
    (explicitCoeff1_explicitCoeff1 _ _ (W.torsionCoeffIncl m) e _ _ _ _ (fun _ ↦ rfl) x).symm

/-- **The `m`-Selmer groups of an elliptic curve and of its abelian variety correspond**, for every
family of extensions `L i` of `K`. -/
theorem toAbelianVarietyTorsionH1Equiv_mem_selmerGroup_iff {I : Type*} {L : I → Type u}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
    {x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    W.toAbelianVarietyTorsionH1Equiv m x ∈
        AbelianVariety.selmerGroup (mulBy W.toAbelianVariety m) τ ↔
      x ∈ W.selmerGroup τ m := by
  rw [AbelianVariety.mem_selmerGroup_iff, mem_selmerGroup_iff,
    explicitCoeff1_kerSubtype_toAbelianVarietyTorsionH1Equiv,
    toAbelianVarietyH1Equiv_mem_shafarevichTateGroup_iff]

end Selmer

/-! ### Number fields -/

section NumberField

variable [NumberField K]

/-- **`Sha(E/K)` of an elliptic curve corresponds to the classical Tate–Shafarevich group of its
abelian variety.** -/
@[simp]
theorem toAbelianVarietyH1Equiv_mem_classicalSha_iff
    {x : H1 (AbsoluteGaloisGroup K) W.PointCoeff} :
    W.toAbelianVarietyH1Equiv x ∈ W.toAbelianVariety.classicalSha ↔ x ∈ W.sha := by
  rw [W.sha_eq_shafarevichTateGroup fun _ ↦ IsSepClosed.lift]
  exact W.toAbelianVarietyH1Equiv_mem_shafarevichTateGroup_iff _

/-- **`Sha(E/K)` of an elliptic curve is the classical Tate–Shafarevich group of its abelian
variety.** -/
def toAbelianVarietyShaEquiv : W.sha ≃+ W.toAbelianVariety.classicalSha :=
  AddSubgroup.congrOfMapEq W.toAbelianVarietyH1Equiv <|
    AddSubgroup.map_equiv_eq_of_forall_mem_iff _ fun _ ↦
      W.toAbelianVarietyH1Equiv_mem_classicalSha_iff

/-- `toAbelianVarietyShaEquiv` is the restriction of `toAbelianVarietyH1Equiv`. -/
@[simp]
theorem coe_toAbelianVarietyShaEquiv (x : W.sha) :
    (W.toAbelianVarietyShaEquiv x :
      H1 (AbsoluteGaloisGroup K) (W.toAbelianVariety.PointCoeff K)) =
      W.toAbelianVarietyH1Equiv x :=
  AddSubgroup.coe_congrOfMapEq_apply _ _ _

/-- The inverse of `toAbelianVarietyShaEquiv` is the restriction of that of
`toAbelianVarietyH1Equiv`. -/
@[simp]
theorem coe_toAbelianVarietyShaEquiv_symm (y : W.toAbelianVariety.classicalSha) :
    (W.toAbelianVarietyShaEquiv.symm y : H1 (AbsoluteGaloisGroup K) W.PointCoeff) =
      W.toAbelianVarietyH1Equiv.symm y :=
  AddSubgroup.coe_congrOfMapEq_symm_apply _ _ _

variable (m : ℕ) (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

variable {m} in
/-- **`Sel_m(E/K)` of an elliptic curve corresponds to the Selmer group of the endomorphism `[m]`**
of its abelian variety, with the local conditions at all places of the number field `K`. -/
theorem toAbelianVarietyTorsionH1Equiv_mem_numberFieldSelmerGroup_iff
    {x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    W.toAbelianVarietyTorsionH1Equiv m x ∈ numberFieldSelmerGroup (mulBy W.toAbelianVariety m) ↔
      x ∈ W.selmerGroup τ m := by
  rw [numberFieldSelmerGroup_eq_selmerGroup _ τ, toAbelianVarietyTorsionH1Equiv_mem_selmerGroup_iff]

/-- **`Sel_m(E/K)` of an elliptic curve is the Selmer group of the endomorphism `[m]` of its abelian
variety**, with the local conditions at all places of the number field `K`. -/
def toAbelianVarietySelmerEquiv :
    W.selmerGroup τ m ≃+ numberFieldSelmerGroup (mulBy W.toAbelianVariety m) :=
  AddSubgroup.congrOfMapEq (W.toAbelianVarietyTorsionH1Equiv m) <|
    AddSubgroup.map_equiv_eq_of_forall_mem_iff _ fun _ ↦
      W.toAbelianVarietyTorsionH1Equiv_mem_numberFieldSelmerGroup_iff τ

variable {m}

/-- `toAbelianVarietySelmerEquiv` is the restriction of `toAbelianVarietyTorsionH1Equiv`. -/
@[simp]
theorem coe_toAbelianVarietySelmerEquiv (x : W.selmerGroup τ m) :
    (W.toAbelianVarietySelmerEquiv m τ x :
      H1 (AbsoluteGaloisGroup K) (KerCoeff K (mulBy W.toAbelianVariety m))) =
      W.toAbelianVarietyTorsionH1Equiv m x :=
  AddSubgroup.coe_congrOfMapEq_apply _ _ _

/-- The inverse of `toAbelianVarietySelmerEquiv` is the restriction of that of
`toAbelianVarietyTorsionH1Equiv`. -/
@[simp]
theorem coe_toAbelianVarietySelmerEquiv_symm
    (y : numberFieldSelmerGroup (mulBy W.toAbelianVariety m)) :
    ((W.toAbelianVarietySelmerEquiv m τ).symm y :
      H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) =
      (W.toAbelianVarietyTorsionH1Equiv m).symm y :=
  AddSubgroup.coe_congrOfMapEq_symm_apply _ _ _

end NumberField

end WeierstrassCurve
