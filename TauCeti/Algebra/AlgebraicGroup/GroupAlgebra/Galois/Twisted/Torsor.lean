/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Hopf
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Twisted
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Descent
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.OfInjective
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# The torsor of a crossed cocycle

Let `L/k` be a finite Galois extension with group `Γ = L ≃ₐ[k] L`, let `M` be an abelian group with
an integral representation `rho` of `Γ`, and let `G` be the affine group over `k` whose coordinate
Hopf algebra is `groupAlgebraInvariants rho`. A crossed cocycle `c` of `Γ` with values in
`G(L) = (Multiplicative M →* Lˣ)` twists the descent action on the trivial torsor `G_L` to
`x ↦ c_σ σ(x)`. This file shows that the fixed algebra `B = groupAlgebraTwistedInvariants c` is the
coordinate algebra of a right `G`-torsor over `k`.

The left multiplication by `c_σ` commutes with the right translations, so the twisted action
commutes with the coaction of the trivial torsor, and the coaction restricts to `B`. After the
faithfully flat base change `k → L`, the Galois map of `B` becomes that of the trivial torsor.

There is no finite-generation assumption on `M` and no restriction on the characteristic.

## Main declarations

* `TauCeti.GaloisDescent.groupAlgebraTwistedInvariantsComoduleAlgebra`: the right coaction of
  `groupAlgebraInvariants rho` on the twisted invariants.
* `TauCeti.GaloisDescent.mapOfCompatibleSMul_map_coact_groupAlgebraTwistedInvariants`: this
  coaction is the comultiplication of `L[Multiplicative M]`.
* `TauCeti.GaloisDescent.injective_mapOfCompatibleSMul_map_val`: this comparison with the tensor
  square over `L` is injective.
* `TauCeti.GaloisDescent.bijective_galoisMap_groupAlgebraTwistedInvariants`: the Galois map of the
  twisted invariants over `k` is bijective.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
variable [FiniteDimensional k L] [IsGalois k L]
variable {rho : Representation ℤ (L ≃ₐ[k] L) M}
variable (c : CrossedCocycle (H := Multiplicative M →* Lˣ) rho.diagonalizablePointsAction)

/-- The split group algebra over the extension field. -/
local notation "A" => MonoidAlgebra L (Multiplicative M)
/-- The coordinate Hopf algebra of the group over the ground field. -/
local notation "H" => groupAlgebraInvariants rho

variable (rho) in
/-- The coordinate algebra `L ⊗[k] H` of the trivial torsor over `L`, with its right coaction. -/
private noncomputable local instance splitInst : ComoduleAlgebra k H (L ⊗[k] H) :=
  ComoduleAlgebra.baseChange L fun r ↦
    (ComoduleAlgebra.coinvariants k H H).algebraMap_mem r

variable (rho) in
/-- `(a ⊗ h) ⊗ h' ↦ (a • h) ⊗ h'`. -/
private noncomputable def splitTensorEquiv : (L ⊗[k] H) ⊗[k] H ≃ₐ[L] A ⊗[L] A :=
  ((Algebra.TensorProduct.congr (groupAlgebraInvariantsBaseChangeEquiv rho)
      (AlgEquiv.refl : H ≃ₐ[k] H)).trans
    (Algebra.TensorProduct.cancelBaseChange k L L A H).symm).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (groupAlgebraInvariantsBaseChangeEquiv rho))

/-- The equivalence `splitTensorEquiv` on a pure tensor. -/
private theorem splitTensorEquiv_tmul (z : L ⊗[k] H) (h : H) :
    splitTensorEquiv rho (z ⊗ₜ[k] h) =
      groupAlgebraInvariantsBaseChangeEquiv rho z ⊗ₜ[L] (h : A) := by
  simp [splitTensorEquiv]

/-- Let `f` act on the trivial torsor and `g` on `L[Multiplicative M]`, such that `f` sends
`a ⊗ h` to `b • g h` for every `h`. Then `f ⊗ id` on the coaction of `a ⊗ h` is `b` times
`g ⊗ id` on the comultiplication of `h`. -/
private theorem splitTensorEquiv_rTensor_coact_tmul (f : L ⊗[k] H →ₗ[k] L ⊗[k] H)
    (g : A →ₗ[L] A) (a b : L)
    (hfg : ∀ h : H, groupAlgebraInvariantsBaseChangeEquiv rho (f (a ⊗ₜ h)) = b • g h) (h : H) :
    splitTensorEquiv rho (f.rTensor H (Comodule.coact (R := k) (C := H) (a ⊗ₜ[k] h))) =
      b • g.rTensor A (Coalgebra.comul (R := L) (h : A)) := by
  have key (t : H ⊗[k] H) : splitTensorEquiv rho
      (f.rTensor H ((Algebra.TensorProduct.assoc k k L L H H).symm (a ⊗ₜ t))) =
      b • g.rTensor A (groupAlgebraInvariantsTensorEquiv rho t : A ⊗[L] A) := by
    induction t with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, AddMemClass.coe_add,
        smul_add]
    | tmul x y => simp [splitTensorEquiv_tmul, TensorProduct.smul_tmul', hfg]
  rw [ComoduleAlgebra.coact_baseChange, ComoduleAlgebra.baseChangeCoact_tmul, key,
    Comodule.instSelf_coact, groupAlgebraInvariantsTensorEquiv_comul,
    groupAlgebraInvariantsComul_apply]

/-- Under `splitTensorEquiv` the coaction of the trivial torsor is the comultiplication. -/
private theorem splitTensorEquiv_coact (z : L ⊗[k] H) :
    splitTensorEquiv rho (Comodule.coact (R := k) (C := H) z) =
      Coalgebra.comul (R := L) (groupAlgebraInvariantsBaseChangeEquiv rho z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [groupAlgebraInvariantsBaseChangeEquiv_tmul, map_smul]
    simpa using splitTensorEquiv_rTensor_coact_tmul (rho := rho) LinearMap.id LinearMap.id a a
      (fun h ↦ by simp) h

/-- The twisted action on the trivial torsor. -/
private noncomputable def splitTwistedAction : (L ≃ₐ[k] L) →* (L ⊗[k] H ≃ₐ[k] L ⊗[k] H) :=
  (AlgEquiv.autCongr
    ((groupAlgebraInvariantsBaseChangeEquiv rho).restrictScalars k).symm).toMonoidHom.comp
      (groupAlgebraTwistedAction c)

/-- The action `splitTwistedAction` is the twisted action, read in `L[Multiplicative M]`. -/
private theorem baseChangeEquiv_splitTwistedAction (σ : L ≃ₐ[k] L) (z : L ⊗[k] H) :
    groupAlgebraInvariantsBaseChangeEquiv rho (splitTwistedAction c σ z) =
      groupAlgebraTwistedAction c σ (groupAlgebraInvariantsBaseChangeEquiv rho z) := by
  simp [splitTwistedAction, AlgEquiv.autCongr_apply]

/-- The twisted action on the trivial torsor is semilinear over `L`. -/
private theorem splitTwistedAction_smul (σ : L ≃ₐ[k] L) (a : L) (z : L ⊗[k] H) :
    splitTwistedAction c σ (a • z) = σ a • splitTwistedAction c σ z := by
  apply (groupAlgebraInvariantsBaseChangeEquiv rho).injective
  simp only [baseChangeEquiv_splitTwistedAction, map_smul, groupAlgebraTwistedAction_smul]

omit [FiniteDimensional k L] [IsGalois k L] in
/-- On `a • h` with `h` invariant, the twisted action moves `a` and twists `h`. -/
private theorem twistedAction_smul_coe (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    groupAlgebraTwistedAction c σ (a • (h : A)) =
      σ a • MonoidAlgebra.charTwist (c σ)⁻¹ (h : A) := by
  rw [groupAlgebraTwistedAction_smul, groupAlgebraTwistedAction_apply,
    (mem_groupAlgebraInvariants_iff rho _).mp h.property]

/-- The twisted action on the trivial torsor commutes with the coaction. -/
private theorem coact_splitTwistedAction (σ : L ≃ₐ[k] L) (z : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (splitTwistedAction c σ z) =
      (splitTwistedAction c σ).toLinearMap.rTensor H (Comodule.coact (R := k) (C := H) z) := by
  apply (splitTensorEquiv rho).injective
  rw [splitTensorEquiv_coact, baseChangeEquiv_splitTwistedAction]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [splitTensorEquiv_rTensor_coact_tmul (splitTwistedAction c σ).toLinearMap
      (MonoidAlgebra.charTwist (c σ)⁻¹).toLinearMap a (σ a) (fun h ↦ by
        simp [baseChangeEquiv_splitTwistedAction, twistedAction_smul_coe,
          -groupAlgebraTwistedAction_smul]),
      groupAlgebraInvariantsBaseChangeEquiv_tmul, twistedAction_smul_coe, map_smul,
      MonoidAlgebra.comul_charTwist]

/-- The inclusion of the twisted invariants in the trivial torsor. -/
private noncomputable def toSplit : groupAlgebraTwistedInvariants c →ₐ[k] L ⊗[k] H :=
  ((groupAlgebraInvariantsBaseChangeEquiv rho).symm.toAlgHom.restrictScalars k).comp
    (groupAlgebraTwistedInvariants c).val

/-- The map `toSplit` is the inclusion, read in `L[Multiplicative M]`. -/
private theorem baseChangeEquiv_toSplit (x : groupAlgebraTwistedInvariants c) :
    groupAlgebraInvariantsBaseChangeEquiv rho (toSplit c x) = x := by
  simp [toSplit]

/-- The inclusion `toSplit` is injective. -/
private theorem toSplit_injective : Function.Injective (toSplit c) :=
  (groupAlgebraInvariantsBaseChangeEquiv rho).symm.injective.comp Subtype.val_injective

/-- The image of `toSplit` consists of the fixed points of the twisted action. -/
private theorem mem_range_toSplit_iff (z : L ⊗[k] H) :
    z ∈ (toSplit c).range ↔ ∀ σ, splitTwistedAction c σ z = z := by
  constructor
  · intro h σ
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp h
    apply (groupAlgebraInvariantsBaseChangeEquiv rho).injective
    rw [baseChangeEquiv_splitTwistedAction]
    rw [baseChangeEquiv_toSplit]
    exact (mem_groupAlgebraTwistedInvariants_iff c _).mp x.property σ
  · intro hz
    refine ⟨⟨groupAlgebraInvariantsBaseChangeEquiv rho z,
      (mem_groupAlgebraTwistedInvariants_iff c _).mpr fun σ ↦ ?_⟩, ?_⟩
    · rw [← baseChangeEquiv_splitTwistedAction, hz]
    · exact (groupAlgebraInvariantsBaseChangeEquiv rho).injective (baseChangeEquiv_toSplit c _)

/-- The coaction of the trivial torsor preserves the image of `toSplit`. -/
private theorem coact_toSplit_mem (x : groupAlgebraTwistedInvariants c) :
    Comodule.coact (R := k) (C := H) (toSplit c x) ∈
      (Algebra.TensorProduct.map (toSplit c) (AlgHom.id k H)).range := by
  refine ComoduleAlgebra.coact_mem_range_map_of_forall_apply_eq
    (fun σ ↦ ⟨(splitTwistedAction c σ).toLinearMap, LinearMap.ext fun z ↦
      (coact_splitTwistedAction c σ z).symm⟩) (toSplit c)
    (fun z hz ↦ (mem_range_toSplit_iff c z).mpr fun σ ↦ ?_) fun σ ↦ ?_
  · simpa only [Comodule.Hom.coe_mk, AlgEquiv.toLinearMap_apply] using hz σ
  · simpa only [Comodule.Hom.coe_mk, AlgEquiv.toLinearMap_apply] using
      (mem_range_toSplit_iff c (toSplit c x)).mp
        ((AlgHom.mem_range _).mpr ⟨x, rfl⟩) σ

/-- The twisted invariants are a right comodule algebra over the invariant Hopf algebra
`groupAlgebraInvariants rho`: the affine group with this coordinate algebra acts on the right of
the spectrum of the twisted invariants. The coaction is the comultiplication of
`L[Multiplicative M]`
(`mapOfCompatibleSMul_map_coact_groupAlgebraTwistedInvariants`). -/
noncomputable instance groupAlgebraTwistedInvariantsComoduleAlgebra :
    ComoduleAlgebra k H (groupAlgebraTwistedInvariants c) :=
  -- This public data field cannot reference the private helpers `splitInst` and `toSplit`.
  letI := ComoduleAlgebra.baseChange L fun r ↦
    (ComoduleAlgebra.coinvariants k H H).algebraMap_mem r
  ComoduleAlgebra.ofInjective
    (((groupAlgebraInvariantsBaseChangeEquiv rho).symm.toAlgHom.restrictScalars k).comp
      (groupAlgebraTwistedInvariants c).val)
    (by exact toSplit_injective c) (by exact coact_toSplit_mem c)

/-- The inclusion `toSplit` intertwines the coactions. -/
private theorem coact_toSplit (x : groupAlgebraTwistedInvariants c) :
    Comodule.coact (R := k) (C := H) (toSplit c x) =
      Algebra.TensorProduct.map (toSplit c) (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) x) :=
  -- The instance on the twisted invariants is by definition
  -- `ComoduleAlgebra.ofInjective (toSplit c)`, for the base-change structure `splitInst`.
  ((congrArg _ (ComoduleAlgebra.coact_ofInjective (toSplit c) (toSplit_injective c)
    (coact_toSplit_mem c) x)).trans (ComoduleAlgebra.map_coactOfInjective _ _ _ x)).symm

/-- `toSplit ⊗ id`, read in the tensor square of `L[Multiplicative M]` over `L`, is the map induced
by the two inclusions. -/
private theorem splitTensorEquiv_map_toSplit (t : groupAlgebraTwistedInvariants c ⊗[k] H) :
    splitTensorEquiv rho (Algebra.TensorProduct.map (toSplit c) (AlgHom.id k H) t) =
      Algebra.TensorProduct.mapOfCompatibleSMul L k k A A
        (Algebra.TensorProduct.map (groupAlgebraTwistedInvariants c).val (H).val t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x h => simp [splitTensorEquiv_tmul, baseChangeEquiv_toSplit]

/-- The coaction on the twisted invariants is the comultiplication of `L[Multiplicative M]`: both
agree in the tensor square of `L[Multiplicative M]` over `L`. -/
theorem mapOfCompatibleSMul_map_coact_groupAlgebraTwistedInvariants
    (x : groupAlgebraTwistedInvariants c) :
    Algebra.TensorProduct.mapOfCompatibleSMul L k k A A
        (Algebra.TensorProduct.map (groupAlgebraTwistedInvariants c).val (H).val
          (Comodule.coact (R := k) (C := H) x)) =
      Coalgebra.comul (R := L) (x : A) := by
  rw [← splitTensorEquiv_map_toSplit, ← coact_toSplit, splitTensorEquiv_coact,
    baseChangeEquiv_toSplit]

/-- The comparison map from `B ⊗[k] H` to the tensor square of `L[Multiplicative M]` over `L`,
for the twisted invariants `B`, is injective. So
`mapOfCompatibleSMul_map_coact_groupAlgebraTwistedInvariants` determines the coaction on `B`. -/
theorem injective_mapOfCompatibleSMul_map_val :
    Function.Injective fun t : groupAlgebraTwistedInvariants c ⊗[k] H ↦
      Algebra.TensorProduct.mapOfCompatibleSMul L k k A A
        (Algebra.TensorProduct.map (groupAlgebraTwistedInvariants c).val (H).val t) := by
  simp only [← splitTensorEquiv_map_toSplit]
  exact (splitTensorEquiv rho).injective.comp
    (Algebra.TensorProduct.map_id_injective (toSplit c) (toSplit_injective c))

/-- **The twisted invariants are the coordinate algebra of a torsor.** The Galois map
`x ⊗ y ↦ (x ⊗ 1) coact(y)` of the twisted invariants `B` over `k` is bijective, so
`(x, g) ↦ (x, x g)` is an isomorphism `Spec B × G ≅ Spec B × Spec B` for the group `G` with
coordinate algebra `groupAlgebraInvariants rho`. As `B` is a nonzero algebra over a field, it is
faithfully flat over `k`. -/
theorem bijective_galoisMap_groupAlgebraTwistedInvariants :
    Function.Bijective (ComoduleAlgebra.galoisMap (R := k) k fun r ↦
      (ComoduleAlgebra.coinvariants k H (groupAlgebraTwistedInvariants c)).algebraMap_mem r) :=
  ComoduleAlgebra.galoisMap_bijective_of_fixedPoints
    (ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange fun r ↦
      (ComoduleAlgebra.coinvariants k H H).algebraMap_mem r)
    (splitTwistedAction c) (splitTwistedAction_smul c) (toSplit c) (toSplit_injective c)
    (mem_range_toSplit_iff c) (coact_toSplit c)
    (ComoduleAlgebra.galoisMap_baseChange_self_bijective L)

end TauCeti.GaloisDescent
