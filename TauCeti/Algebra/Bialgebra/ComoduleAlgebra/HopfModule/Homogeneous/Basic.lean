/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Fiber.RationalPoint
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Antipode
import TauCeti.Algebra.Coalgebra.Comodule.FlipCoact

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
* `H` is faithfully flat over the image of the orbit map. If `k` is a field, the orbit is closed,
  `A` and `H` are of finite type and `H` is geometrically reduced, this is
  `TauCeti.ComoduleAlgebra.faithfullyFlat_range_orbitAlgHom`.

The representation `Ind V` is defined when `H` is flat over `k`, which is automatic over a field.
Without this flatness, the projection `M → V` still restricts to a bijection from the invariants of
`G` in `M` to the invariants of `S` in `V`. There is no hypothesis on the stabilizer: over a field,
it need not be reduced, connected or linearly reductive.

The proof is faithfully flat descent along the orbit map. Let `D` be the image of `A → H`. The
antipode shows that the map `H ⊗[D] M → H ⊗[k] V`, `h ⊗ m ↦ ∑ h m₁ ⊗ m₀`, is bijective. The same
fact for the equivariant module `H`, whose fibre is the coordinate ring of `S`, shows that the
multiplication `H ⊗[D] Ind V → H ⊗[k] V` is injective. So `M → Ind V` is bijective after base change
to `H`, and hence it is bijective. The map `M → V ⊗ H` underlying `M → Ind V` even becomes a split
injection after base change to `H`. So it stays injective after tensoring with `H` over `k`, and
this shows that a vector of `M` is invariant if its image `v ⊗ 1` is.

## Main results

* `TauCeti.IsRelativeHopfModule.inducedLift_bijective_of_isFiberProjection`: an equivariant module
  on a closed orbit is induced from its fibre, for any model of the stabilizer and of the fibre.
* `TauCeti.IsRelativeHopfModule.inducedLift_mkQ_fiberKerSubcomodule_bijective`: the same statement
  for the fibre `M ⧸ (ker q) M` and the quotient of `H` by the Hopf ideal of the stabilizer.
* `TauCeti.IsRelativeHopfModule.bijOn_fixedSubcomodule_of_isFiberProjection`: the projection to the
  fibre is a bijection from the invariants of `M` to the invariants of the stabilizer in the fibre.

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

open Comodule (coact fixedSubcomodule flipCoact flipCoact_apply)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

section OrbitCoact

variable {k H A M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [AddCommGroup V] [Module k V]

variable (H) in
/-- The map `m ↦ ∑ m₁ ⊗ π m₀`. -/
private noncomputable def orbitCoact (π : M →ₗ[k] V) : M →ₗ[k] H ⊗[k] V :=
  π.lTensor H ∘ₗ flipCoact

private theorem orbitCoact_apply (π : M →ₗ[k] V) (m : M) :
    orbitCoact H π m = TensorProduct.comm k V H (π.rTensor H (coact m)) := by
  rw [orbitCoact, LinearMap.comp_apply, flipCoact_apply, LinearMap.lTensor_comm]

variable [IsRelativeHopfModule k H A M]

/-- The map `orbitCoact` is semilinear for the orbit map `A → H` if `A` acts on `V` through `q`. -/
private theorem orbitCoact_smul (q : A →ₐ[k] k) {π : M →ₗ[k] V}
    (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m) (a : A) (m : M) :
    orbitCoact H π (a • m) = orbitAlgHom H q a • orbitCoact H π m := by
  have h (c : H) (x : V ⊗[k] H) : TensorProduct.comm k V H ((LinearMap.mul k H c).lTensor V x) =
      c • TensorProduct.comm k V H x := by
    induction x with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul v d => simp [TensorProduct.smul_tmul']
  rw [orbitCoact_apply, orbitCoact_apply, rTensor_coact_smul hπ, h]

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
      Comodule.mulCoact_tmul, orbitCoact_apply]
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
private theorem compare_injective (hπs : Function.Surjective π)
    (hker : ∀ m, π m = 0 → m ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A M)) :
    Function.Injective (compare hD hπ hs) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨t, rfl⟩ := TensorProduct.mapOfCompatibleSMul_surjective D k H H M x
  rw [compare_mapOfCompatibleSMul, LinearEquiv.map_eq_zero_iff] at hx
  obtain ⟨y, hy⟩ := (rTensor_exact H (LinearMap.exact_subtype_ker_map π) hπs _).mp hx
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

private theorem compare_bijective (hπs : Function.Surjective π)
    (hker : ∀ m, π m = 0 → m ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A M)) :
    Function.Bijective (compare hD hπ hs) :=
  ⟨compare_injective hD hπ hs hπs hker, compare_surjective hD hπ hs hπs⟩

include hD hπ hs in
/-- If `H` is faithfully flat over `D`, then the map `m ↦ ∑ π m₀ ⊗ m₁` stays injective after
tensoring with a module `P` over `k`: the comparison map is bijective, so this map is a split
injection after base change to `H`. -/
private theorem rTensor_comp_coact_injective [Module.FaithfullyFlat D H]
    (hπs : Function.Surjective π)
    (hker : ∀ m, π m = 0 → m ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A M))
    (P : Type*) [AddCommGroup P] [Module k P] :
    Function.Injective ((π.rTensor H ∘ₗ coact).rTensor P) := by
  let g : M ⊗[k] P →ₗ[D] (H ⊗[k] V) ⊗[k] P :=
    TensorProduct.AlgebraTensorModule.rTensor k P (orbitCoactLinear hD hπ hs)
  let e : H ⊗[D] M ≃ₗ[k] H ⊗[k] V := (LinearEquiv.ofBijective (compare hD hπ hs)
    (compare_bijective hD hπ hs hπs hker)).restrictScalars k
  have h (x : H ⊗[D] (M ⊗[k] P)) : LinearMap.liftBaseChange H .id (g.lTensor H x) =
      e.rTensor P ((TensorProduct.AlgebraTensorModule.assoc k D H H M P).symm x) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h y =>
      induction y with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul m p =>
        have he : e (h ⊗ₜ m) = h • orbitCoact H π m := by
          rw [LinearEquiv.restrictScalars_apply, LinearEquiv.ofBijective_apply, compare_tmul]
        simp [g, he, orbitCoactLinear_apply, TensorProduct.smul_tmul']
  have hg : Function.Injective g := by
    refine (Module.FaithfullyFlat.lTensor_injective_iff_injective D H
      (N := M ⊗[k] P) (N' := (H ⊗[k] V) ⊗[k] P) g).mp
      (.of_comp (f := LinearMap.liftBaseChange H .id) ?_)
    rw [show _ ∘ _ = _ from funext h]
    exact (e.rTensor P).injective.comp (LinearEquiv.injective _)
  have hgo (x : M ⊗[k] P) : g x = (TensorProduct.comm k V H).toLinearMap.rTensor P
      ((π.rTensor H ∘ₗ coact).rTensor P x) := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m p => simp [g, orbitCoactLinear_apply, orbitCoact_apply]
  exact fun x y hxy ↦ hg (by rw [hgo, hgo, hxy])

end Descent

section Invariant

variable {k H A D B V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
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
    (flipCoact (k := k) (C := B) (V := V)).baseChange H

variable (V) in
/-- The induced comodule `Ind_f V`, as a `D`-submodule of `H ⊗[k] V`. -/
private noncomputable def inducedSubmodule : Submodule D (H ⊗[k] V) :=
  LinearMap.eqLocus ((coactFiber H B V).restrictScalars D) (translate V hD hf hs)

/-- Up to the order of the factors, `inducedSubmodule` is the equalizer that defines the induced
comodule, see `TauCeti.Comodule.mem_induced_iff`. -/
private theorem comm_mem_inducedSubmodule_iff (t : V ⊗[k] H) :
    TensorProduct.comm k V H t ∈ inducedSubmodule V hD hf hs ↔
      (coact (R := k) (C := B) (M := V)).rTensor H t = (TensorProduct.assoc k V B H).symm
        (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ Coalgebra.comul).lTensor V t) := by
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
        LinearMap.baseChange_tmul, LinearMap.rTensor_tmul, flipCoact_apply]
      induction coact (R := k) (C := B) v with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul x y => simp [e]
  have h₂ (t : V ⊗[k] H) : translate V hD hf hs (TensorProduct.comm k V H t) =
      e ((TensorProduct.assoc k V B H).symm
        (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ Coalgebra.comul).lTensor V t)) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v h =>
      simp only [translate, TensorProduct.comm_tmul, orbitCoactLinear_apply, orbitCoact_apply,
        TensorProduct.AlgebraTensorModule.rTensor_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, Comodule.instSelf_coact]
      induction Coalgebra.comul (R := k) h with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
      | tmul x y => simp [e]
  rw [← e.injective.eq_iff, ← h₁, ← h₂]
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
    (compare_bijective hD hf hs hfs hker)).restrictScalars k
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

omit [Module A M] [IsScalarTower k A M] [IsRelativeHopfModule k H A M] [Module D M]
  [IsScalarTower A D M] [IsScalarTower k D M] in
/-- For a morphism `π` of comodules over `B`, the tensor `∑ π m₀ ⊗ m₁` lies in the equalizer that
defines the comodule induced from `V`. -/
private theorem rTensor_coact_rTensor_coact
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V) (m : M) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    (coact (R := k) (C := B) (M := V)).rTensor H (π.toLinearMap.rTensor H (coact m)) =
      (TensorProduct.assoc k V B H).symm (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ
        Coalgebra.comul).lTensor V (π.toLinearMap.rTensor H (coact m))) := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  have h : coact (R := k) (C := B) (M := V) ∘ₗ π.toLinearMap =
      TensorProduct.map π.toLinearMap (f.toCoalgHom : H →ₗ[k] B) ∘ₗ coact (R := k) (C := H) := by
    ext m
    rw [LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap, ← π.map_coact_apply,
      Comodule.corestrict_coact_apply, TensorProduct.map_map, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass]
  rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply,
    ← Comodule.coassoc_symm_apply, LinearMap.rTensor_def, TensorProduct.map_map_assoc_symm,
    ← LinearMap.rTensor_def, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor,
    ← LinearMap.comp_apply (LinearMap.lTensor V _), LinearMap.lTensor_comp_rTensor]

include hD hf hs in
/-- If `H` is faithfully flat over `D`, then each element of the equalizer that defines the comodule
induced from `V` comes from `M`. -/
private theorem exists_rTensor_coact_eq [Module.FaithfullyFlat D H]
    (hfs : Function.Surjective f)
    (hker : ∀ h, (f.toCoalgHom : H →ₗ[k] B) h = 0 →
      h ∈ RingHom.ker (q : A →+* k) • (⊤ : Submodule A H))
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπs : Function.Surjective π) (hπ : ∀ (a : A) (m : M), π (a • m) = q a • π m)
    {t : V ⊗[k] H}
    (ht : (coact (R := k) (C := B) (M := V)).rTensor H t = (TensorProduct.assoc k V B H).symm
      (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ Coalgebra.comul).lTensor V t)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    ∃ m, π.toLinearMap.rTensor H (coact m) = t := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  let φ : M →ₗ[D] inducedSubmodule V hD hf hs :=
    (orbitCoactLinear (π := π.toLinearMap) hD hπ hs).codRestrict _ fun m ↦ by
      rw [orbitCoactLinear_apply, orbitCoact_apply, comm_mem_inducedSubmodule_iff]
      exact rTensor_coact_rTensor_coact π m
  have hμ (x : H ⊗[D] M) : (inducedSubmodule V hD hf hs).subtype.liftBaseChange H
      (φ.lTensor H x) = compare (π := π.toLinearMap) hD hπ hs x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul h m =>
      rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, compare_tmul,
        Submodule.subtype_apply, LinearMap.codRestrict_apply, orbitCoactLinear_apply]
  have hφ : Function.Surjective φ := by
    refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective D H
      (N := M) (N' := inducedSubmodule V hD hf hs) φ).mp fun y ↦ ?_
    obtain ⟨x, hx⟩ := compare_surjective hD hπ hs hπs
      ((inducedSubmodule V hD hf hs).subtype.liftBaseChange H y)
    exact ⟨x, liftBaseChange_inducedSubmodule_injective hD hf hs hfs hker ((hμ x).trans hx)⟩
  obtain ⟨m, hm⟩ := hφ ⟨_, (comm_mem_inducedSubmodule_iff hD hf hs t).mpr ht⟩
  refine ⟨m, (TensorProduct.comm k V H).injective ?_⟩
  have h := congrArg Subtype.val hm
  rwa [LinearMap.codRestrict_apply, orbitCoactLinear_apply, orbitCoact_apply] at h

end Invariant

section Main

variable {k H A B M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [IsRelativeHopfModule k H A M] [Ring B] [Bialgebra k B]
  [AddCommGroup V] [Module k V] [Comodule k B V]

/-- **Descent along the orbit map.** For an equivariant module `M` on a closed orbit, the map
`m ↦ ∑ π m₀ ⊗ m₁` is injective, also after tensoring with `H`, and its image is the equalizer that
defines the comodule induced from the fibre. Flatness of `H` over `k` is not needed. -/
private theorem rTensor_comp_coact_descent {q : A →ₐ[k] k}
    {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hfs : Function.Surjective f)
    (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0)
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberProjection q π.toLinearMap) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    Function.Injective (π.toLinearMap.rTensor H ∘ₗ coact) ∧
      Function.Injective ((π.toLinearMap.rTensor H ∘ₗ coact).rTensor H) ∧
      ∀ t : V ⊗[k] H, (coact (R := k) (C := B) (M := V)).rTensor H t =
        (TensorProduct.assoc k V B H).symm
          (((f.toCoalgHom : H →ₗ[k] B).rTensor H ∘ₗ Coalgebra.comul).lTensor V t) →
        ∃ m, π.toLinearMap.rTensor H (coact m) = t := by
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
  -- By construction `algebraMap A H` is the orbit map, and that is equivariant.
  have hA : algebraMap A H = (orbitAlgHom H q : A →+* H) := rfl
  have : IsScalarTower A D H := .of_algebraMap_eq fun a ↦ rfl
  have : IsScalarTower k A H := .of_algebraMap_eq fun c ↦ ((orbitAlgHom H q).commutes c).symm
  have : IsRelativeHopfModule k H A H := .of_coact_algebraMap (ComoduleAlgebra.coact_orbitAlgHom q)
  have hπker (m : M) := (hπ.apply_eq_zero_iff m).mp
  have hinj := rTensor_comp_coact_injective (D := D) hD hπ.map_smul hs hπ.surjective hπker H
  refine ⟨fun m m' h ↦ ?_, hinj, fun t ht ↦ exists_rTensor_coact_eq (D := D) hD (fun a h ↦ ?_) hs
    hfs (fun h hh ↦ ?_) π hπ.surjective hπ.map_smul ht⟩
  · have h1 : m ⊗ₜ[k] (1 : H) = m' ⊗ₜ 1 := hinj (by
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h])
    simpa using congrArg (TensorProduct.rid k M ∘ Coalgebra.counit.lTensor M) h1
  · have h0 : f (orbitAlgHom H q (a - algebraMap k A (q a))) = 0 :=
      hf.ge (Ideal.mem_map_of_mem (orbitAlgHom H q : A →+* H) (by simp [RingHom.mem_ker]))
    rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero, AlgHomClass.commutes] at h0
    rw [Algebra.smul_def, hA, BialgHom.toCoalgHom_toLinearMap]
    simp [h0, Algebra.smul_def]
  · have hh : h ∈ RingHom.ker (f : H →+* B) := by
      rwa [BialgHom.toCoalgHom_toLinearMap] at hh
    rwa [Ideal.smul_top_eq_map, hA, Submodule.restrictScalars_mem, ← hf]

/-- **Equivariant modules on a closed orbit are induced.** Let `G = Spec H` act on `X = Spec A` over
`k`, where `H` is flat, and let `q` be a point of `X` over `k` such that `H` is faithfully flat over
the image of the orbit map `A → H`. Let `M` be a relative Hopf module over `A` on which the kernel
of the orbit map acts as zero, so that `M` lives on the orbit. Let `f : H → B` be a
surjective morphism of bialgebras whose kernel is the ideal of the stabilizer of `q`, so that
`Spec B` is the stabilizer. Let `π : M → V` be a morphism of `B`-comodules which identifies `V` with
the fibre of `M` at `q`. Then the morphism `M → Ind_f V` that corresponds to `π` under Frobenius
reciprocity is bijective. -/
theorem inducedLift_bijective_of_isFiberProjection [Module.Flat k H] {q : A →ₐ[k] k}
    {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hfs : Function.Surjective f)
    (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0)
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberProjection q π.toLinearMap) :
    Function.Bijective (Comodule.inducedLift f.toCoalgHom π) := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  obtain ⟨hinj, -, hsurj⟩ := rTensor_comp_coact_descent hfs hf hM π hπ
  refine ⟨fun m m' h ↦ hinj ?_, fun t ↦ ?_⟩
  · rw [LinearMap.comp_apply, ← Comodule.coe_inducedLift_apply, h, Comodule.coe_inducedLift_apply,
      LinearMap.comp_apply]
  · obtain ⟨m, hm⟩ := hsurj t ((Comodule.mem_induced_iff _).mp t.property)
    exact ⟨m, Subtype.ext ((Comodule.coe_inducedLift_apply ..).trans hm)⟩

attribute [local instance] Comodule.cofree in
/-- **Invariants of an equivariant module on a closed orbit.** Under the hypotheses of
`TauCeti.IsRelativeHopfModule.inducedLift_bijective_of_isFiberProjection`, but without flatness of
`H` over `k`, the projection `π` to the fibre at `q` restricts to a bijection from the invariants of
`M` to the invariants of the stabilizer of `q` in the fibre. -/
theorem bijOn_fixedSubcomodule_of_isFiberProjection {q : A →ₐ[k] k}
    {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hfs : Function.Surjective f)
    (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0)
    (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
    (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberProjection q π.toLinearMap) :
    Set.BijOn π (fixedSubcomodule k H M) (fixedSubcomodule k B V) := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  obtain ⟨hinj, hinjH, hsurj⟩ := rTensor_comp_coact_descent hfs hf hM π hπ
  -- The morphism `m ↦ ∑ π m₀ ⊗ m₁` into the cofree comodule.
  let ψ := Comodule.Hom.cofreeLift (C := H) π.toLinearMap
  refine ⟨fun m hm ↦ ?_, fun m hm m' hm' h ↦ hinj ?_, fun v hv ↦ ?_⟩
  · rw [SetLike.mem_coe, Comodule.mem_fixedSubcomodule] at hm ⊢
    rw [← π.map_coact_apply, Comodule.corestrict_coact_apply, hm]
    simp
  · rw [SetLike.mem_coe, Comodule.mem_fixedSubcomodule] at hm hm'
    simp [hm, hm', h]
  · rw [SetLike.mem_coe, Comodule.mem_fixedSubcomodule] at hv
    obtain ⟨m, hm⟩ := hsurj (v ⊗ₜ 1) (by simp [hv, Algebra.TensorProduct.one_def])
    refine ⟨m, ?_, ?_⟩
    · rw [SetLike.mem_coe, Comodule.mem_fixedSubcomodule]
      refine hinjH ?_
      rw [← Comodule.Hom.cofreeLift_toLinearMap, LinearMap.rTensor_def, ψ.map_coact_apply]
      simp [ψ, hm, Algebra.TensorProduct.one_def]
    · have h := LinearMap.congr_fun
        (Comodule.Hom.cofreeCounit_comp_cofreeLift (C := H) π.toLinearMap) m
      rw [LinearMap.comp_apply, Comodule.Hom.cofreeLift_toLinearMap, LinearMap.comp_apply, hm] at h
      simpa [Comodule.cofreeCounit_def] using h.symm

/-- **Equivariant modules on a closed orbit**, for the canonical model of the fibre: `M` is induced
from the fibre `M ⧸ (ker q) M`, as a representation of the stabilizer of `q`. -/
theorem inducedLift_mkQ_fiberKerSubcomodule_bijective [Module.Flat k H] (q : A →ₐ[k] k)
    [Module.FaithfullyFlat (orbitAlgHom H q).range H]
    (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0) :
    letI I := (stabilizerHopfIdeal H q).toIdeal
    letI f : H →ₐc[k] H ⧸ I := Bialgebra.Quotient.mkBialgHom I
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    Function.Bijective (Comodule.inducedLift f.toCoalgHom
      (fiberKerSubcomodule M (Bialgebra.Quotient.ker_mkBialgHom I).ge).mkQ) :=
  inducedLift_bijective_of_isFiberProjection (Bialgebra.Quotient.mkBialgHom_surjective _)
    (Bialgebra.Quotient.ker_mkBialgHom _) hM _ (isFiberProjection_mkQ_fiberKerSubcomodule _)

end Main

end TauCeti.IsRelativeHopfModule
