/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Kernel
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Orbit.Space
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.NumberTheory.LocalField.Unramified.Completion.AlgebraicClosure

/-!
# The Newton map on Kottwitz's set

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its arithmetic Frobenius, and `G` an affine group over `E`. The Newton morphism
`ν_b : D → G_{Breve E}` of `b ∈ G(Breve E)` depends on `b`, but its `G(Breve E)`-conjugacy class
depends only on the class of `b` in Kottwitz's set `B(G)`, and it is fixed by the Frobenius because
`σ(ν_b) = b⁻¹ ν_b b`.

For `G` of finite type this file constructs the *Newton map* `ν : B(G) → N(G)` to the Newton orbit
space `TauCeti.NewtonOrbitSpace E H`, the set of the `Gal(E^{alg}/E)`-invariant conjugacy classes of
homomorphisms `D → G` over `E^{alg}`. The value at the class of `b` is the unique element which
becomes the class of `ν_b` over an algebraically closed field `M` containing `E^{alg}` and
`Breve E`. It depends neither on `M` nor on the embeddings into `M`. No smoothness, connectedness or
reductivity is assumed, and `E` may have any characteristic.

Existence holds because classes of homomorphisms `D → G` do not change under an extension of
algebraically closed fields. For the invariance under `Gal(E^{alg}/E)`, choose `M` such that every
element of this group extends to `M` and acts on `Breve E` through its restriction to the maximal
unramified extension. Then inertia fixes the class, since it acts trivially on `Breve E`, and a
Frobenius lift fixes it by the formula for `σ(ν_b)`. As the stabilizer of the class is open, it is
the whole group.

## Main definitions

All names are in the namespace `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `newtonClass`: the `G(Breve E)`-conjugacy class of the Newton morphisms of a class in `B(G)`.
* `newtonMap`: the Newton map `ν : B(G) → N(G)`.

## Main results

* `mapScalars_newtonMap`, `newtonMap_eq_iff`: the characterization of the Newton map.
* `newtonMap_mapDomain`: the Newton map is functorial in `G`.
* `IsNewtonRepresentative.newtonMap_eq`: the value at a class with a rational Newton representative
  `ν : D → G` is the class of `ν`.
* `newtonMap_eq_ofHom_iff_of_isCentralPoint`: for central `ν` the converse holds.
* `isBasic_iff_exists_newtonMap_eq_ofHom`: the basic classes are those whose value is the class of a
  central homomorphism over `E`.
* `mem_newtonKernel_iff_newtonMap_eq`: the Newton kernel is the fibre over the trivial class.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §1.
-/

public section

open ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

section NewtonHom

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommSemiring H] [HopfAlgebra E H]

/-- The Newton morphism of `σ(b)` is the Frobenius conjugate of the Newton morphism of `b`. -/
theorem mapScalars_frobenius_newtonHom (b : WithConv (H →ₐ[E] Breve E)) :
    BialgHom.mapScalars (frobenius E : Breve E →ₐ[E] Breve E) (newtonHom b) =
      newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) := by
  refine BialgHom.mapScalars_eq_iff.2 fun h ↦ ?_
  have hb := newtonHom_mapValue_frobenius_rTensor b (1 ⊗ₜ h)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hb
  ext x
  simpa using congrArg (·.coeff x) hb

/-- The Newton morphism of the `σ`-conjugate `g b σ(g)⁻¹` is the conjugate by `g` of the Newton
morphism of `b`. -/
theorem newtonHom_mul_mul_mapValue_inv_eq_smul (b g : WithConv (H →ₐ[E] Breve E)) :
    newtonHom (g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) =
      GaloisPoints.equiv E H (Breve E) g • newtonHom b := by
  rw [newtonHom_mul_mul_mapValue_inv, GaloisPoints.smul_bialgHom_def,
    GaloisPoints.baseChangeEquiv_apply, MulEquiv.symm_apply_apply]

namespace KottwitzSet

/-- The `G(Breve E)`-conjugacy class of the Newton morphisms `ν_b` of the elements `b` of a class in
Kottwitz's set `B(G)`. -/
noncomputable def newtonClass (x : KottwitzSet E H) :
    DiagonalizableHomClasses E H (Multiplicative ℚ) (Breve E) :=
  MonoidHom.TwistedConjClasses.lift
    (fun b : WithConv (H →ₐ[E] Breve E) ↦ DiagonalizableHomClasses.mk (newtonHom b))
    (fun g b ↦ by rw [newtonHom_mul_mul_mapValue_inv_eq_smul, DiagonalizableHomClasses.mk_smul]) x

/-- The conjugacy class attached to the class of `b` is the class of `ν_b`. -/
@[simp]
theorem newtonClass_mk (b : WithConv (H →ₐ[E] Breve E)) :
    newtonClass (.mk _ b : KottwitzSet E H) = .mk (newtonHom b) :=
  MonoidHom.TwistedConjClasses.lift_mk ..

/-- The conjugacy class of the Newton morphisms is functorial in `G`. -/
@[simp]
theorem newtonClass_mapDomain {H' : Type*} [CommSemiring H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H)
    (x : KottwitzSet E H) : newtonClass (AlgHom.TwistedConjClasses.mapDomain _ f x) =
      DiagonalizableHomClasses.map f x.newtonClass := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, newtonClass_mk, newtonClass_mk,
    DiagonalizableHomClasses.map_mk, newtonHom_comp_map]

/-- **The Frobenius fixes the conjugacy class of the Newton morphism**, since
`σ(ν_b) = b⁻¹ ν_b b`. -/
@[simp]
theorem frobenius_smul_newtonClass (x : KottwitzSet E H) :
    (frobenius E : Breve E ≃ₐ[E] Breve E) • x.newtonClass = x.newtonClass := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  have h : newtonHom (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      GaloisPoints.equiv E H (Breve E) b⁻¹ • newtonHom b := by
    rw [newtonHom_mapValue_frobenius_eq_comp_pointConjugationBialgEquiv_inv,
      GaloisPoints.smul_bialgHom_def, GaloisPoints.baseChangeEquiv_apply,
      MulEquiv.symm_apply_apply]
  rw [newtonClass_mk, DiagonalizableHomClasses.smul_mk, mapScalars_frobenius_newtonHom, h,
    DiagonalizableHomClasses.mk_smul]

end KottwitzSet

end NewtonHom

namespace KottwitzSet

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.FiniteType E H]

/-- Over some algebraically closed field containing `E^{alg}` and `Breve E`, the class of the Newton
morphism comes from the Newton orbit space. -/
private theorem exists_newtonOrbitSpace (x : KottwitzSet E H) :
    ∃ (q : NewtonOrbitSpace E H) (M : Type u) (_ : Field M) (_ : IsAlgClosed M) (_ : Algebra E M)
      (ι : AlgebraicClosure E →ₐ[E] M) (j : Breve E →ₐ[E] M),
      DiagonalizableHomClasses.mapScalars ι q.val =
        DiagonalizableHomClasses.mapScalars j x.newtonClass := by
  obtain ⟨M, _, _, _, ι, j, -, hT⟩ := exists_isAlgClosed_forall_exists_algEquiv_extends_galAction E
  obtain ⟨c, hc⟩ := SlopeProtorus.mapScalars_surjective ι
    (DiagonalizableHomClasses.mapScalars j x.newtonClass)
  let : MulAction (Field.absoluteGaloisGroup E)
      (DiagonalizableHomClasses E H (Multiplicative ℚ) (AlgebraicClosure E)) :=
    MulAction.compHom _ Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom
  have hact (σ : Field.absoluteGaloisGroup E) :
      σ • c = Field.absoluteGaloisGroup.toAlgEquiv σ • c :=
    MulAction.compHom_smul_def ..
  -- If the action of `σ` on `Breve E` fixes the class of the Newton morphism, then `σ` fixes `c`.
  have key (σ : Field.absoluteGaloisGroup E)
      (hσ : galAction (restrictMaximalUnramifiedHom E σ) • x.newtonClass = x.newtonClass) :
      σ • c = c := by
    obtain ⟨T, hTι, hTj⟩ := hT σ
    rw [hact]
    exact DiagonalizableHomClasses.smul_eq_self_of_mapScalars_eq
      (DiagonalizableHomClasses.mapScalars_injective ι) hc hTι hTj hσ
  have hopen : IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup E) c :
      Set (Field.absoluteGaloisGroup E)) := by
    -- The absolute Galois group inherits the Krull topology of these automorphisms.
    have hcont : Continuous (Field.absoluteGaloisGroup.toAlgEquiv (k := E)) := continuous_id
    convert (DiagonalizableHomClasses.isOpen_stabilizer c).preimage hcont using 1
    ext σ
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, hact]
  -- Inertia acts trivially on `Breve E`, and a Frobenius lift acts as the Frobenius.
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift (K := E)
  have hfix (σ : Field.absoluteGaloisGroup E) : σ • c = c := by
    refine hφ.smul_eq_self_of_forall_mem_inertiaSubgroup (Subgroup.isClosed_of_isOpen _ hopen)
      (fun g hg ↦ key g ?_) (key φ ?_) σ
    · rw [← ker_restrictMaximalUnramifiedHom, MonoidHom.mem_ker] at hg
      rw [hg, map_one, one_smul]
    · rw [isArithFrobeniusLift_def.1 hφ, ← frobenius_eq_galAction]
      exact frobenius_smul_newtonClass x
  refine ⟨⟨c, fun σ ↦ ?_⟩, M, inferInstance, inferInstance, inferInstance, ι, j, hc⟩
  simpa only [hact, MulEquiv.apply_symm_apply] using
    hfix (Field.absoluteGaloisGroup.toAlgEquiv.symm σ)

/-- **The Newton map** `ν : B(G) → N(G)` of an affine group `G = Spec H` of finite type over a
nonarchimedean local field `E`. Its value at the class of `b` is the element of the Newton orbit
space which becomes the conjugacy class of `ν_b` over every algebraically closed field containing
`E^{alg}` and `Breve E` (`mapScalars_newtonMap`). -/
noncomputable def newtonMap (x : KottwitzSet E H) : NewtonOrbitSpace E H :=
  (exists_newtonOrbitSpace x).choose

/-- **The Newton map in terms of the Newton morphism**: for all embeddings of `E^{alg}` and
`Breve E` into an algebraically closed field `M` over `E`, the classes over `M` given by `ν(x)` and
by the Newton morphisms of the elements of `x` agree. -/
theorem mapScalars_newtonMap (x : KottwitzSet E H) {M : Type*} [Field M] [IsAlgClosed M]
    [Algebra E M] (ι : AlgebraicClosure E →ₐ[E] M) (j : Breve E →ₐ[E] M) :
    DiagonalizableHomClasses.mapScalars ι x.newtonMap.val =
      DiagonalizableHomClasses.mapScalars j x.newtonClass := by
  obtain ⟨_, _, _, _, _, _, h⟩ := (exists_newtonOrbitSpace x).choose_spec
  exact DiagonalizableHomClasses.mapScalars_eq_mapScalars_of_isAlgClosed x.newtonMap.property h ι j

/-- **Characterization of the Newton map**: `ν(x)` is the only element of `N(G)` whose class agrees
with the class of the Newton morphisms of `x` over an algebraically closed field containing
`E^{alg}` and `Breve E`. -/
theorem newtonMap_eq_iff {x : KottwitzSet E H} {q : NewtonOrbitSpace E H} {M : Type*} [Field M]
    [IsAlgClosed M] [Algebra E M] (ι : AlgebraicClosure E →ₐ[E] M) (j : Breve E →ₐ[E] M) :
    x.newtonMap = q ↔ DiagonalizableHomClasses.mapScalars ι q.val =
      DiagonalizableHomClasses.mapScalars j x.newtonClass := by
  rw [← mapScalars_newtonMap x ι j, (DiagonalizableHomClasses.mapScalars_injective ι).eq_iff,
    Subtype.val_inj, eq_comm]

/-- **The Newton map is functorial in `G`.** -/
@[simp]
theorem newtonMap_mapDomain {H' : Type u} [CommRing H'] [HopfAlgebra E H'] [Algebra.FiniteType E H']
    (f : H' →ₐc[E] H) (x : KottwitzSet E H) :
    newtonMap (AlgHom.TwistedConjClasses.mapDomain _ f x) = NewtonOrbitSpace.map f x.newtonMap := by
  let j : Breve E →ₐ[E] AlgebraicClosure (Breve E) := IsScalarTower.toAlgHom E _ _
  rw [newtonMap_eq_iff IsAlgClosed.lift j, newtonClass_mapDomain,
    NewtonOrbitSpace.coe_map, ← DiagonalizableHomClasses.map_mapScalars, mapScalars_newtonMap x _ j,
    DiagonalizableHomClasses.map_mapScalars]

/-- If `ν : D → G` is a rational Newton representative of `x`, then `ν(x)` is the class of `ν`. -/
theorem IsNewtonRepresentative.newtonMap_eq {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E} (h : x.IsNewtonRepresentative ν) :
    x.newtonMap = .ofHom ν := by
  let j : Breve E →ₐ[E] AlgebraicClosure (Breve E) := IsScalarTower.toAlgHom E _ _
  obtain ⟨b, rfl, hb⟩ := isNewtonRepresentative_def.1 h
  rw [newtonMap_eq_iff IsAlgClosed.lift j, newtonClass_mk, hb, NewtonOrbitSpace.coe_ofHom,
    DiagonalizableHomClasses.mapScalars_mk, DiagonalizableHomClasses.mapScalars_mk,
    BialgHom.mapScalars_monoidAlgebraBaseChange, BialgHom.mapScalars_monoidAlgebraBaseChange]

variable (E H) in
/-- The value of the Newton map at the class of `1` is the class of the trivial homomorphism. -/
@[simp]
theorem newtonMap_mk_one : newtonMap (.mk _ 1 : KottwitzSet E H) = .ofHom
    ((Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
      (Bialgebra.counitBialgHom E H)) :=
  (isNewtonRepresentative_mk_one E H).newtonMap_eq

/-- **The Newton map detects central representatives**: for a central homomorphism `ν : D → G` over
`E`, the value `ν(x)` is the class of `ν` exactly when `ν` is a rational Newton representative
of `x`. -/
theorem newtonMap_eq_ofHom_iff_of_isCentralPoint {x : KottwitzSet E H}
    {ν : H →ₐc[E] SlopeProtorus.CoordinateRing E}
    (hν : HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom)) :
    x.newtonMap = .ofHom ν ↔ x.IsNewtonRepresentative ν := by
  refine ⟨fun h ↦ ?_, IsNewtonRepresentative.newtonMap_eq⟩
  let j : Breve E →ₐ[E] AlgebraicClosure (Breve E) := IsScalarTower.toAlgHom E _ _
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [newtonMap_eq_iff IsAlgClosed.lift j, newtonClass_mk, NewtonOrbitSpace.coe_ofHom,
    DiagonalizableHomClasses.mapScalars_mk, DiagonalizableHomClasses.mapScalars_mk,
    BialgHom.mapScalars_monoidAlgebraBaseChange, eq_comm,
    DiagonalizableHomClasses.mk_eq_mk_iff_of_isCentralPoint
      ((BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff ν).2 hν),
    ← BialgHom.mapScalars_monoidAlgebraBaseChange j] at h
  exact isNewtonRepresentative_def.2 ⟨b, rfl, BialgHom.mapScalars_injective j.injective h⟩

/-- **A class is basic exactly when its Newton point is the class of a central homomorphism
`D → G` over `E`.** -/
theorem isBasic_iff_exists_newtonMap_eq_ofHom {x : KottwitzSet E H} :
    x.IsBasic ↔ ∃ ν : H →ₐc[E] SlopeProtorus.CoordinateRing E,
      HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) ∧ x.newtonMap = .ofHom ν := by
  rw [isBasic_iff_exists_isNewtonRepresentative_isCentralPoint]
  exact exists_congr fun ν ↦ and_comm.trans <| and_congr_right fun hν ↦
    (newtonMap_eq_ofHom_iff_of_isCentralPoint hν).symm

/-- **The Newton kernel is the fibre of the Newton map** over the class of the trivial
homomorphism. -/
theorem mem_newtonKernel_iff_newtonMap_eq {x : KottwitzSet E H} :
    x ∈ newtonKernel E H ↔ x.newtonMap = .ofHom
      ((Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
        (Bialgebra.counitBialgHom E H)) := by
  rw [mem_newtonKernel_iff_isNewtonRepresentative, newtonMap_eq_ofHom_iff_of_isCentralPoint]
  exact (isNewtonRepresentative_mk_one E H).isBasic_iff.1 (isBasic_mk_one E H)

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
