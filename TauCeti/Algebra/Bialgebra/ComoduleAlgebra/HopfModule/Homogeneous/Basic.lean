/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Fiber.RationalPoint
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Antipode

/-!
# Equivariant modules on a closed orbit are induced from the stabilizer

Let the affine group scheme `G = Spec H` act on the right on `X = Spec A` over a commutative ring
`k`, let `q` be a point of `X` over `k`, and let `S` be its stabilizer. The fibre at `q` of a
`G`-equivariant quasi-coherent module `M` on `X` is a representation `V` of `S`. This file proves
that if `M` is supported on the orbit of `q`, and the orbit is closed, then `M` is the
representation of `G` induced from `V`. More precisely, the morphism `M → Ind V` that
corresponds to the projection `M → V` under Frobenius reciprocity is bijective.

Two hypotheses express that `M` lives on a closed orbit.

* The functions on `X` that vanish on the orbit, that is, the kernel of the orbit map `A → H`, act
  as zero on `M`.
* `H` is faithfully flat over the image of the orbit map. For a closed orbit, `A` and `H` of finite
  type and `H` geometrically reduced, this is
  `TauCeti.ComoduleAlgebra.faithfullyFlat_range_orbitAlgHom`.

The algebra `H` must also be flat over `k`, which is automatic over a field. There is no hypothesis
on the stabilizer: over a field, it need not be reduced, connected or linearly reductive.

The proof is faithfully flat descent along the orbit map. Let `D` be the image of `A → H`. The
antipode shows that the map `H ⊗[D] M → H ⊗[k] V`, `h ⊗ m ↦ ∑ h m₁ ⊗ m₀`, is bijective. The same
fact for the equivariant module `H`, whose fibre is the coordinate ring of `S`, shows that the
multiplication `H ⊗[D] Ind V → H ⊗[k] V` is injective. So `M → Ind V` is bijective after base change
to `H`, and hence it is bijective.

## Main results

* `TauCeti.IsRelativeHopfModule.inducedLift_bijective_of_isFiberMap`: an equivariant module on a
  closed orbit is induced from its fibre, for any model of the stabilizer and of the fibre.
* `TauCeti.IsRelativeHopfModule.inducedLift_mkQ_fiberSubcomodule_bijective`: the same statement for
  the fibre `M ⧸ (ker q) M` and the quotient of `H` by the Hopf ideal of the stabilizer.

## References

* M. Takeuchi, *Relative Hopf modules—equivalences and freeness criteria*, J. Algebra 60 (1979),
  452–471.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.5.
* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

section OrbitCoact

variable {k H A M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [AddCommGroup V] [Module k V]

variable (H) in
/-- The map `m ↦ ∑ m₁ ⊗ π m₀`. -/
private noncomputable def orbitCoact (π : M →ₗ[k] V) : M →ₗ[k] H ⊗[k] V :=
  (TensorProduct.comm k V H).toLinearMap ∘ₗ π.rTensor H ∘ₗ coact

variable [IsRelativeHopfModule k H A M]

/-- The map `orbitCoact` is semilinear for the orbit map `A → H` if `A` acts on `V` through `q`. -/
private theorem orbitCoact_smul (q : A →ₐ[k] k) {π : M →ₗ[k] V}
    (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m) (a : A) (m : M) :
    orbitCoact H π (a • m) = orbitAlgHom H q a • orbitCoact H π m := by
  have h (x : A ⊗[k] H) (y : M ⊗[k] H) :
      TensorProduct.comm k V H (π.rTensor H (tensorSMul k H A M x y)) =
        TensorProduct.lid k H (TensorProduct.map q.toLinearMap LinearMap.id x) •
          TensorProduct.comm k V H (π.rTensor H y) := by
    induction x with
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_smul, hx, hx']
    | tmul a h =>
      induction y with
      | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
      | tmul m h' =>
        simp [hπ, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  simp only [orbitCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [coact_smul_eq_tensorSMul, h, ComoduleAlgebra.orbitAlgHom_apply,
    Comodule.matrixCoefficient_def]

end OrbitCoact

section Descent

variable {k H A D M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A] {q : A →ₐ[k] k}
  [CommRing D] [Algebra k D] [Algebra A D] [Algebra D H] [IsScalarTower k D H]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [Module D M] [IsScalarTower A D M] [IsScalarTower k D M]
  [AddCommGroup V] [Module k V]
  (hD : ∀ a, algebraMap D H (algebraMap A D a) = orbitAlgHom H q a)

local notation "κ" => TensorProduct.mapOfCompatibleSMul D k H H M

variable [IsRelativeHopfModule k H A M]

include hD in
/-- The antipode shear, with values in `H ⊗[D] M`, is linear over `A` through `q`. -/
private theorem mapOfCompatibleSMul_mulCoactEquiv_symm_smul (a : A) (m : M) (h : H) :
    κ ((Comodule.mulCoactEquiv k H M).symm ((a • m) ⊗ₜ h)) =
      q a • κ ((Comodule.mulCoactEquiv k H M).symm (m ⊗ₜ h)) := by
  have key (x : A ⊗[k] H) (y : M ⊗[k] H) :
      κ (Comodule.antipodeShear k H M (tensorSMul k H A M x y ⊗ₜ h)) =
        Algebra.TensorProduct.lift (orbitAlgHom H q) (HopfAlgebra.antipodeAlgHom k H)
          (fun _ _ ↦ .all _ _) x • κ (Comodule.antipodeShear k H M (y ⊗ₜ h)) := by
    induction x with
    | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, add_smul, hx, hx']
    | tmul a c =>
      induction y with
      | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, smul_add, hy, hy']
      | tmul m c' =>
        rw [tensorSMul_tmul_tmul, Comodule.antipodeShear_tmul, Comodule.antipodeShear_tmul,
          TensorProduct.mapOfCompatibleSMul_tmul, TensorProduct.mapOfCompatibleSMul_tmul,
          ← algebraMap_smul D a m, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
          Algebra.smul_def, hD, HopfAlgebra.antipode_mul_distrib]
        simp [mul_assoc]
  rw [Comodule.mulCoactEquiv_symm_tmul, Comodule.mulCoactEquiv_symm_tmul,
    coact_smul_eq_tensorSMul, key]
  have := AlgHom.congr_fun (ComoduleAlgebra.orbitAlgHom_pointAct_antipodeAlgHom (H := H) q) a
  rw [AlgHom.pointAct_apply] at this
  rw [this, AlgHom.comp_apply, Algebra.ofId_apply, algebraMap_smul]

variable {π : M →ₗ[k] V} (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m)
  (hs : Function.Surjective (algebraMap A D))

/-- The map `m ↦ ∑ m₁ ⊗ π m₀`, as a `D`-linear map. -/
private noncomputable def orbitCoactLinear : M →ₗ[D] H ⊗[k] V where
  toFun := orbitCoact H π
  map_add' := map_add _
  map_smul' d m := by
    obtain ⟨a, rfl⟩ := hs d
    rw [RingHom.id_apply, algebraMap_smul, orbitCoact_smul q hπ, ← hD, algebraMap_smul]

omit [IsScalarTower k D M] in
private theorem orbitCoactLinear_apply (m : M) :
    orbitCoactLinear hD hπ hs m = orbitCoact H π m := rfl

/-- The comparison map `H ⊗[D] M → H ⊗[k] V`, `h ⊗ m ↦ ∑ h m₁ ⊗ π m₀`. -/
private noncomputable def compare : H ⊗[D] M →ₗ[H] H ⊗[k] V :=
  (orbitCoactLinear hD hπ hs).liftBaseChange H

omit [IsScalarTower k D M] in
private theorem compare_tmul (h : H) (m : M) :
    compare hD hπ hs (h ⊗ₜ m) = h • orbitCoact H π m :=
  LinearMap.liftBaseChange_tmul ..

/-- On `H ⊗[k] M` the comparison map is the shear `h ⊗ m ↦ ∑ m₀ ⊗ h m₁`, followed by `π`. -/
private theorem compare_mapOfCompatibleSMul (t : H ⊗[k] M) :
    compare hD hπ hs (κ t) =
      TensorProduct.comm k V H (π.rTensor H (Comodule.mulCoactEquiv k H M t)) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul h m =>
    rw [TensorProduct.mapOfCompatibleSMul_tmul, compare_tmul, Comodule.mulCoactEquiv_apply,
      Comodule.mulCoact_tmul]
    simp only [orbitCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    induction coact (R := k) (C := H) m with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul m' h' => simp [TensorProduct.smul_tmul']

private theorem compare_surjective (hπs : Function.Surjective π) :
    Function.Surjective (compare hD hπ hs) := by
  have h : Function.Surjective fun t : H ⊗[k] M ↦
      TensorProduct.comm k V H (π.rTensor H (Comodule.mulCoactEquiv k H M t)) :=
    (TensorProduct.comm k V H).surjective.comp
      ((LinearMap.rTensor_surjective H hπs).comp (Comodule.mulCoactEquiv k H M).surjective)
  intro y
  obtain ⟨t, rfl⟩ := h y
  exact ⟨κ t, compare_mapOfCompatibleSMul hD hπ hs t⟩

/-- The comparison map is injective if the kernel of `π` is `(ker q) M`: the antipode shear, which
is the inverse of the shear, takes `ker π ⊗ H` to zero in `H ⊗[D] M`. -/
private theorem compare_injective [Module.Flat k H]
    (hker : ∀ m, π m = 0 → m ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A M)) :
    Function.Injective (compare hD hπ hs) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨t, rfl⟩ := TensorProduct.mapOfCompatibleSMul_surjective D k H H M x
  rw [compare_mapOfCompatibleSMul, LinearEquiv.map_eq_zero_iff] at hx
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map π) _).mp hx
  rw [← (Comodule.mulCoactEquiv k H M).symm_apply_apply t, ← hy]
  clear hy hx
  induction y with
  | add y y' hy hy' => simp only [map_add, hy, hy', add_zero]
  | tmul n h =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    refine Submodule.smul_induction_on (hker n n.property) (fun a ha m _ ↦ ?_) fun m m' hm hm' ↦ ?_
    · have ha : q a = 0 := RingHom.mem_ker.mp ha
      rw [mapOfCompatibleSMul_mulCoactEquiv_symm_smul hD, ha, zero_smul]
    · rw [TensorProduct.add_tmul, map_add, map_add, hm, hm', add_zero]

end Descent

section Invariant

variable {k H A D B V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Module.Flat k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A] {q : A →ₐ[k] k}
  [CommRing D] [Algebra k D] [Algebra A D] [Algebra D H] [IsScalarTower k D H]
  [Algebra A H] [IsScalarTower k A H] [IsScalarTower A D H] [IsRelativeHopfModule k H A H]
  [Ring B] [Bialgebra k B] {f : H →ₐc[k] B}
  [AddCommGroup V] [Module k V] [Comodule k B V]
  (hD : ∀ a, algebraMap D H (algebraMap A D a) = orbitAlgHom H q a)
  (hf : ∀ (a : A) (h : H), (f.toCoalgHom : H →ₗ[k] B) (a • h) = q a • (f.toCoalgHom : H →ₗ[k] B) h)
  (hs : Function.Surjective (algebraMap A D))

variable (V) in
/-- The map `h ⊗ v ↦ ∑ (h₂ ⊗ f h₁) ⊗ v`. -/
private noncomputable def translate : H ⊗[k] V →ₗ[D] (H ⊗[k] B) ⊗[k] V :=
  TensorProduct.AlgebraTensorModule.rTensor k V (orbitCoactLinear hD hf hs)

variable (H B V) in
/-- The map `h ⊗ v ↦ ∑ (h ⊗ v₁) ⊗ v₀`. -/
private noncomputable def coactFiber : H ⊗[k] V →ₗ[H] (H ⊗[k] B) ⊗[k] V :=
  (TensorProduct.AlgebraTensorModule.assoc k k H H B V).symm.toLinearMap ∘ₗ
    ((TensorProduct.comm k V B).toLinearMap ∘ₗ coact).baseChange H

variable (V) in
/-- The induced comodule `Ind_f V`, as a `D`-submodule of `H ⊗[k] V`. -/
private noncomputable def inducedSubmodule : Submodule D (H ⊗[k] V) :=
  LinearMap.eqLocus ((coactFiber H B V).restrictScalars D) (translate V hD hf hs)

/-- Up to the order of the factors, `inducedSubmodule` is the induced comodule. -/
private theorem comm_mem_inducedSubmodule_iff (t : V ⊗[k] H) :
    TensorProduct.comm k V H t ∈ inducedSubmodule V hD hf hs ↔
      t ∈ Comodule.induced f.toCoalgHom V := by
  let e : (V ⊗[k] B) ⊗[k] H ≃ₗ[k] (H ⊗[k] B) ⊗[k] V :=
    (TensorProduct.comm k (V ⊗[k] B) H).trans
      ((LinearEquiv.lTensor H (TensorProduct.comm k V B)).trans
        (TensorProduct.assoc k H B V).symm)
  have h₁ (t : V ⊗[k] H) : coactFiber H B V (TensorProduct.comm k V H t) =
      e ((coact (R := k) (C := B) (M := V)).rTensor H t) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v h =>
      simp only [coactFiber, TensorProduct.comm_tmul, LinearMap.comp_apply,
        LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
      induction coact (R := k) (C := B) v with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul x y => simp [e]
  have h₂ (t : V ⊗[k] H) : translate V hD hf hs (TensorProduct.comm k V H t) =
      e ((TensorProduct.assoc k V B H).symm
        (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ Coalgebra.comul).lTensor V t)) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v h =>
      simp only [translate, TensorProduct.comm_tmul, orbitCoactLinear_apply, orbitCoact,
        TensorProduct.AlgebraTensorModule.rTensor_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, Comodule.instSelf_coact]
      induction Coalgebra.comul (R := k) h with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul x y => simp [e]
  rw [Comodule.mem_induced_iff, ← e.injective.eq_iff, ← h₁, ← h₂]
  exact LinearMap.mem_eqLocus

/-- If `H` is flat over `D`, then the multiplication `H ⊗[D] Ind_f V → H ⊗[k] V` is injective. -/
private theorem liftBaseChange_inducedSubmodule_injective [Module.Flat D H]
    (hfs : Function.Surjective f)
    (hker : ∀ h, (f.toCoalgHom : H →ₗ[k] B) h = 0 →
      h ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A H)) :
    Function.Injective ((inducedSubmodule V hD hf hs).subtype.liftBaseChange H) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let c : H ⊗[D] (H ⊗[k] V) →ₗ[H] (H ⊗[k] B) ⊗[k] V :=
    TensorProduct.AlgebraTensorModule.rTensor k V (compare hD hf hs) ∘ₗ
      (TensorProduct.AlgebraTensorModule.assoc k D H H H V).symm.toLinearMap
  let e : H ⊗[D] H ≃ₗ[k] H ⊗[k] B := (LinearEquiv.ofBijective (compare hD hf hs)
    ⟨compare_injective hD hf hs hker, compare_surjective hD hf hs hfs⟩).restrictScalars k
  have hc : Function.Injective c :=
    (e.rTensor V).injective.comp
      (TensorProduct.AlgebraTensorModule.assoc k D H H H V).symm.injective
  have h (x : H ⊗[D] inducedSubmodule V hD hf hs) :
      c ((inducedSubmodule V hD hf hs).subtype.lTensor H x) =
        coactFiber H B V ((inducedSubmodule V hD hf hs).subtype.liftBaseChange H x) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h t =>
      have ht : coactFiber H B V t.val = translate V hD hf hs t.val := t.property
      rw [LinearMap.liftBaseChange_tmul, map_smul, Submodule.subtype_apply, ht,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      induction t.val with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
      | tmul h' v => simp [c, translate, compare_tmul, orbitCoactLinear_apply,
          TensorProduct.smul_tmul']
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := H) _
    (inducedSubmodule V hD hf hs).subtype_injective (hc ?_)
  rw [h, hx, map_zero, map_zero, map_zero]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [Comodule k H M] [IsRelativeHopfModule k H A M] [Module D M] [IsScalarTower A D M]
  [IsScalarTower k D M]

include hD hf hs in
/-- The main theorem of this file, for an algebra `D` over which `H` is faithfully flat and to which
the action of `A` on `M` descends. -/
private theorem inducedLift_bijective_of_faithfullyFlat [Module.FaithfullyFlat D H]
    (hfs : Function.Surjective f)
    (hker : ∀ h, (f.toCoalgHom : H →ₗ[k] B) h = 0 →
      h ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A H))
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπs : Function.Surjective π) (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m)
    (hπker : ∀ m, π m = 0 → m ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A M)) :
    Function.Bijective (Comodule.inducedLift f.toCoalgHom π) := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  have hcoe (m : M) : TensorProduct.comm k V H (Comodule.inducedLift f.toCoalgHom π m) =
      orbitCoactLinear (π := π.toLinearMap) hD hπ hs m := by
    rw [Comodule.coe_inducedLift_apply, orbitCoactLinear_apply]
    simp only [orbitCoact, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let φ : M →ₗ[D] inducedSubmodule V hD hf hs :=
    (orbitCoactLinear (π := π.toLinearMap) hD hπ hs).codRestrict _ fun m ↦ by
      rw [← hcoe, comm_mem_inducedSubmodule_iff]
      exact (Comodule.inducedLift f.toCoalgHom π m).property
  have hμ (x : H ⊗[D] M) : (inducedSubmodule V hD hf hs).subtype.liftBaseChange H
      (φ.lTensor H x) = compare (π := π.toLinearMap) hD hπ hs x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h m =>
      rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, compare_tmul,
        Submodule.subtype_apply, LinearMap.codRestrict_apply, orbitCoactLinear_apply]
  have hφ : Function.Bijective φ := by
    refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective D H
      (N := M) (N' := inducedSubmodule V hD hf hs) φ).mp ?_
    refine ⟨.of_comp (f := (inducedSubmodule V hD hf hs).subtype.liftBaseChange H) ?_,
      fun y ↦ ?_⟩
    · rw [show _ ∘ _ = compare hD hπ hs from funext hμ]
      exact compare_injective hD hπ hs hπker
    · obtain ⟨x, hx⟩ := compare_surjective hD hπ hs hπs
        ((inducedSubmodule V hD hf hs).subtype.liftBaseChange H y)
      exact ⟨x, liftBaseChange_inducedSubmodule_injective hD hf hs hfs hker ((hμ x).trans hx)⟩
  refine ⟨fun m m' h ↦ hφ.injective (Subtype.ext ?_), fun t ↦ ?_⟩
  · exact (hcoe m).symm.trans ((congrArg (fun t ↦ TensorProduct.comm k V H t.val) h).trans
      (hcoe m'))
  · obtain ⟨m, hm⟩ := hφ.surjective
      ⟨TensorProduct.comm k V H t, (comm_mem_inducedSubmodule_iff hD hf hs _).mpr t.property⟩
    exact ⟨m, Subtype.ext ((TensorProduct.comm k V H).injective
      ((hcoe m).trans (congrArg Subtype.val hm)))⟩

end Invariant

section Main

variable {k H A B M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [IsRelativeHopfModule k H A M] [Ring B] [Bialgebra k B]
  [AddCommGroup V] [Module k V] [Comodule k B V]

/-- `H` is a relative Hopf module over `A`, for the orbit map. -/
private theorem isRelativeHopfModule_of_algebraMap_eq [Algebra A H] [IsScalarTower k A H]
    (q : A →ₐ[k] k) (h : ∀ a, algebraMap A H a = orbitAlgHom H q a) :
    IsRelativeHopfModule k H A H where
  coact_smul a x := by
    rw [Algebra.smul_def, h, ComoduleAlgebra.coact_mul, ComoduleAlgebra.coact_orbitAlgHom,
      Comodule.tensorCoact_tmul, rTensor_lsmul_tensorCombine_tmul]
    induction coact (R := k) (C := H) a with
    | add x y hx hy => simp only [map_add, add_mul, LinearMap.add_apply, hx, hy]
    | tmul a c =>
      induction coact (R := k) (C := H) x with
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul b d => simp [Algebra.smul_def, h]

/-- **Equivariant modules on a closed orbit are induced.** Let `G = Spec H` act on `X = Spec A` over
`k`, where `H` is flat, and let `q` be a point of `X` over `k` such that `H` is faithfully flat over
the image of the orbit map `A → H`. Let `M` be a relative Hopf module over `A` on which the kernel
of the orbit map acts as zero, so that `M` lives on the orbit. Let `f : H → B` be a
surjective morphism of bialgebras whose kernel is the ideal of the stabilizer of `q`, so that
`Spec B` is the stabilizer. Let `π : M → V` be a morphism of `B`-comodules which identifies `V` with
the fibre of `M` at `q`. Then the morphism `M → Ind_f V` that corresponds to `π` under Frobenius
reciprocity is bijective. -/
theorem inducedLift_bijective_of_isFiberMap [Module.Flat k H] {q : A →ₐ[k] k}
    {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hfs : Function.Surjective f)
    (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0)
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberMap q π.toLinearMap) :
    Function.Bijective (Comodule.inducedLift f.toCoalgHom π) := by
  rw [ComoduleAlgebra.stabilizerHopfIdeal_toIdeal] at hf
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  -- The action of `A` on `M` descends to the image `D` of the orbit map.
  let D := (orbitAlgHom H q).range
  let : Algebra A D := (orbitAlgHom H q).rangeRestrict.toRingHom.toAlgebra
  have hs : Function.Surjective (algebraMap A D) := (orbitAlgHom H q).rangeRestrict_surjective
  have hD (a : A) : algebraMap D H (algebraMap A D a) = orbitAlgHom H q a := rfl
  let : SMul D M := ⟨fun d m ↦ Function.surjInv hs d • m⟩
  have hsmul (a : A) (m : M) : algebraMap A D a • m = a • m := by
    refine sub_eq_zero.mp ((sub_smul _ _ m).symm.trans (hM _ ?_ m))
    rw [map_sub, ← hD, ← hD, Function.surjInv_eq hs, sub_self]
  let : Module D M := hs.moduleLeft (algebraMap A D) hsmul
  have : IsScalarTower A D M := .of_algebraMap_smul hsmul
  have : IsScalarTower k A D := .of_algebraMap_eq fun c ↦
    Subtype.ext ((orbitAlgHom H q).commutes c).symm
  have : IsScalarTower k D M := .of_algebraMap_smul fun c m ↦ by
    rw [IsScalarTower.algebraMap_apply k A D, hsmul, algebraMap_smul]
  let : Algebra A H := (orbitAlgHom H q : A →+* H).toAlgebra
  have : IsScalarTower A D H := .of_algebraMap_eq fun a ↦ rfl
  have : IsScalarTower k A H := .of_algebraMap_eq fun c ↦ ((orbitAlgHom H q).commutes c).symm
  have := isRelativeHopfModule_of_algebraMap_eq (H := H) q fun _ ↦ rfl
  have hker (a : A) : a - algebraMap k A (q a) ∈ RingHom.ker (q : A →+* k) := by
    simp [RingHom.mem_ker]
  refine inducedLift_bijective_of_faithfullyFlat (D := D) hD (fun a h ↦ ?_) hs hfs (fun h hh ↦ ?_) π
    hπ.surjective hπ.map_smul fun m ↦ (hπ.apply_eq_zero_iff m).mp
  · have h0 : f (orbitAlgHom H q (a - algebraMap k A (q a))) = 0 :=
      hf.ge (Ideal.mem_map_of_mem (orbitAlgHom H q : A →+* H) (hker a))
    rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at h0
    have h1 : f (orbitAlgHom H q a * h) = q a • f h := by
      rw [map_mul, h0, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul]
    -- By construction `a : A` acts on `H` as multiplication by its image under the orbit map.
    exact h1
  · rw [Ideal.smul_top_eq_map]
    exact hf.le hh

/-- **Equivariant modules on a closed orbit**, for the canonical model of the fibre: `M` is induced
from the fibre `M ⧸ (ker q) M`, as a representation of the stabilizer of `q`. -/
theorem inducedLift_mkQ_fiberSubcomodule_bijective [Module.Flat k H] (q : A →ₐ[k] k)
    [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0) :
    letI I := (stabilizerHopfIdeal H q).toIdeal
    letI f : H →ₐc[k] H ⧸ I := Bialgebra.Quotient.mkBialgHom I
    haveI hf : RingHom.ker (f : H →+* H ⧸ I) = I := Ideal.mk_ker
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    Function.Bijective (Comodule.inducedLift f.toCoalgHom (fiberSubcomodule M hf.ge).mkQ) := by
  let I := (stabilizerHopfIdeal H q).toIdeal
  let f : H →ₐc[k] H ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hf : RingHom.ker (f : H →+* H ⧸ I) = I := Ideal.mk_ker
  exact inducedLift_bijective_of_isFiberMap Ideal.Quotient.mk_surjective hf hM _
    (isFiberMap_mkQ_fiberSubcomodule hf.ge)

end Main

end TauCeti.IsRelativeHopfModule
