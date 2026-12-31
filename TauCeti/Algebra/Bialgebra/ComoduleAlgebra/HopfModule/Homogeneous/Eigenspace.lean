/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Invariants
public import TauCeti.LinearAlgebra.Eigenspace.Character
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Submodule
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Invariant functions on equivariant modules near an open and closed orbit

Let the affine group scheme `G = Spec H` act on `X = Spec A` over a commutative ring `k`, and let
`N` be a `G`-equivariant module on `X`. The invariant functions `A^G` act on the invariants `N^G`. A
point `q` of `X` over `k` gives the character `a ↦ q a` of `A^G`, and so a generalized eigenspace in
`N^G`. In general it is larger than the joint eigenspace, and it depends on `N` near all the points
of `X` that the invariant functions do not separate from `q`.

This file treats the case in which the orbit of `q` is open and closed: it is the subscheme `e = 1`
for an invariant idempotent `e` of `A`. In this case the generalized eigenspace consists of the
invariants that are supported on the orbit, and it is the joint eigenspace. If moreover `H` is
faithfully flat over the image of the orbit map, evaluation at `q` is an isomorphism from it to the
invariants of the stabilizer of `q` in the fibre of `N` at `q`. The file
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Open` gives conditions under which
the idempotent `e` exists, and shows that it is automatically invariant if `H` is flat.

For `N = M ⊗ W` with a representation `W` of `G`, this is the shape of the formula of Lafforgue and
Zhu for the part of the cohomology of the stacks of shtukas over an elliptic Langlands parameter
`σ`. There `X` is a space of parameters, `q` is `σ`, the invariant functions are the excursion
operators, and the stabilizer is the centralizer of `σ`. The elements of the Weil group are
equivariant functions on `X` with values in the dual group. On the generalized eigenspace they act
on the factor `W` through their values at `σ`. In contrast to
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Invariants`, the module `M` is not
assumed to live on the orbit.

## Main definitions

* `TauCeti.IsRelativeHopfModule.fixedAction`: the action of `A^G` on `N^G`.
* `TauCeti.IsRelativeHopfModule.maxGenCharSpaceFiberEquiv`: the generalized eigenspace in `N^G` is
  isomorphic to the invariants of the stabilizer in the fibre.
* `TauCeti.IsRelativeHopfModule.maxGenCharSpaceTensorFiberEquiv`: the same for `(M ⊗ W)^G`.

## Main results

* `TauCeti.IsRelativeHopfModule.mem_maxGenCharSpace_iff`: the generalized eigenspace consists of the
  invariants fixed by `e`.
* `TauCeti.IsRelativeHopfModule.maxGenCharSpace_eq_iInf_eigenspace`: the generalized eigenspace is
  the joint eigenspace.
* `TauCeti.IsRelativeHopfModule.coe_maxGenCharSpaceTensorFiberEquiv_tensorPointsRepresentation`: on
  the generalized eigenspace, an equivariant point acts through its value at `q`.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact fixedSubcomodule tensorPointsRepresentation)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

section Action

variable (k H A N : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N]

/-- **The action of the invariant functions on the invariants of an equivariant module**: the
algebra `A^G` of the coinvariants of `A` acts on the invariants `N^G` of a relative Hopf module `N`.
-/
noncomputable def fixedAction :
    ComoduleAlgebra.coinvariants k H A →ₐ[k] Module.End k (fixedSubcomodule k H N) where
  toFun a := (smulHom N a.property).fixedMap
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_smul]
  commutes' r := by ext; simp

variable {k H A N}

/-- An invariant function acts on `N^G` as it does on `N`. -/
@[simp]
theorem coe_fixedAction_apply (a : ComoduleAlgebra.coinvariants k H A)
    (n : fixedSubcomodule k H N) : (fixedAction k H A N a n : N) = (a : A) • (n : N) := by
  simp [fixedAction]

end Action

section Eigenspace

variable {k H A N : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N] {q : A →ₐ[k] k} {e : A}
  (he : e ∈ ComoduleAlgebra.coinvariants k H A) (hidem : IsIdempotentElem e)
  (hI : RingHom.ker (orbitAlgHom H q : A →+* H) = Ideal.span {1 - e})

include hI in
omit [Module k N] [IsScalarTower k A N] [Comodule k H N] [IsRelativeHopfModule k H A N] in
private theorem smul_eq_zero_of_orbitAlgHom_eq_zero {a : A} (ha : orbitAlgHom H q a = 0) {n : N}
    (hn : e • n = n) : a • n = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hI ▸ RingHom.mem_ker.mpr ha)
  rw [mul_smul, sub_smul, one_smul, hn, sub_self, smul_zero]

include hI in
private theorem apply_one_sub_eq_zero : q (1 - e) = 0 :=
  RingHom.mem_ker.mp <| ComoduleAlgebra.ker_orbitAlgHom_le_ker (H := H) q <|
    hI ▸ Ideal.mem_span_singleton_self _

include hI in
private theorem mem_iInf_eigenspace_of_smul_eq {n : fixedSubcomodule k H N} (hn : e • (n : N) = n) :
    n ∈ ⨅ a, (fixedAction k H A N a).eigenspace (q a) := by
  refine Submodule.mem_iInf _ |>.mpr fun a ↦ Module.End.mem_eigenspace_iff.mpr <| Subtype.ext ?_
  -- The invariant function `a` is constant on the orbit.
  have ha : orbitAlgHom H q a = algebraMap k H (q a) := by
    rw [ComoduleAlgebra.orbitAlgHom_apply, Comodule.matrixCoefficient_def,
      ComoduleAlgebra.mem_coinvariants.mp a.property]
    simp [Algebra.algebraMap_eq_smul_one]
  have h := smul_eq_zero_of_orbitAlgHom_eq_zero hI (a := (a : A) - algebraMap k A (q a))
    (by simp [ha]) hn
  rw [sub_smul, algebraMap_smul, sub_eq_zero] at h
  rw [coe_fixedAction_apply, h, SetLike.val_smul]

include he hidem hI in
/-- Let the orbit of `q` be the open and closed subscheme `e = 1`, for an invariant idempotent `e`.
An invariant of `N` lies in the generalized eigenspace of `A^G` for the character `a ↦ q a` if and
only if `e` fixes it, that is, if it is supported on the orbit. -/
theorem mem_maxGenCharSpace_iff {n : fixedSubcomodule k H N} :
    n ∈ (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a) ↔ e • (n : N) = n := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ AlgHom.iInf_eigenspace_le_maxGenCharSpace _ _
    (mem_iInf_eigenspace_of_smul_eq hI hn)⟩
  let f : ComoduleAlgebra.coinvariants k H A := ⟨1 - e, sub_mem (one_mem _) he⟩
  have hf : IsIdempotentElem f := Subtype.ext hidem.one_sub
  obtain ⟨m, hm⟩ := AlgHom.exists_pow_apply_eq_zero_of_mem_maxGenCharSpace _ hn (a := f)
    (apply_one_sub_eq_zero hI)
  have h : fixedAction k H A N f n = 0 := by
    rw [← hf.pow_succ_eq m, map_pow, pow_succ', mul_apply_eq_comp, hm, map_zero]
  have h' := congrArg Subtype.val h
  rw [coe_fixedAction_apply, sub_smul, one_smul] at h'
  exact (sub_eq_zero.mp h').symm

include he hidem hI in
/-- **Generalized eigenspaces of the invariant functions are eigenspaces.** Let the orbit of `q` be
the open and closed subscheme `e = 1`, for an invariant idempotent `e`. On the invariants of a
relative Hopf module `N`, the generalized eigenspace of `A^G` for the character `a ↦ q a` is the
joint eigenspace. No finiteness of `N` is needed. -/
theorem maxGenCharSpace_eq_iInf_eigenspace :
    (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a) =
      ⨅ a, (fixedAction k H A N a).eigenspace (q a) :=
  le_antisymm (fun _ hn ↦
      mem_iInf_eigenspace_of_smul_eq hI ((mem_maxGenCharSpace_iff he hidem hI).mp hn))
    (AlgHom.iInf_eigenspace_le_maxGenCharSpace _ _)

variable {B V : Type*} [Ring B] [Bialgebra k B] [AddCommGroup V] [Module k V] [Comodule k B V]
  {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
  (hfs : Function.Surjective f) (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
  (π : letI := Comodule.Corestrict (M := N) f.toCoalgHom; Comodule.Hom k B N V)
  (hπ : letI := Comodule.Corestrict (M := N) f.toCoalgHom; IsFiberProjection q π.toLinearMap)

include he hidem hI hfs hf hπ in
/-- **Invariants supported on an open and closed orbit.** Let the orbit of `q` be the open and
closed subscheme `e = 1`, for an invariant idempotent `e`, and let `π : N → V` be the projection to
the fibre at `q`. Then `π` restricts to a bijection from the invariants of `N` that `e` fixes to the
invariants of the stabilizer of `q` in `V`. Unlike in
`TauCeti.IsRelativeHopfModule.bijOn_fixedSubcomodule_of_isFiberProjection`, `N` need not live on the
orbit. -/
theorem bijOn_setOf_smul_eq :
    Set.BijOn π {n | n ∈ fixedSubcomodule k H N ∧ e • n = n} (fixedSubcomodule k B V) := by
  -- The part `P = e N` of `N` over the orbit is a relative Hopf module with the same fibre at `q`.
  let P : Submodule A N := Submodule.torsionBy A N (1 - e)
  have hP {n : N} : n ∈ P ↔ e • n = n := by
    rw [Submodule.mem_torsionBy_iff, sub_smul, one_smul, sub_eq_zero, eq_comm]
  have hstab : ∀ n ∈ P, coact (R := k) (C := H) n ∈
      LinearMap.range ((P.restrictScalars k).subtype.rTensor H) := fun n hn ↦ by
    rw [← hP.mp hn, coact_smul_of_mem_coinvariants he]
    induction coact (R := k) (C := H) n with
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
    | tmul m h => exact ⟨⟨e • m, hP.mpr (by rw [smul_smul, hidem.eq])⟩ ⊗ₜ h, by
        simp [TensorProduct.smul_tmul']⟩
  have hinj : Function.Injective ((P.restrictScalars k).subtype.rTensor (H ⊗[k] H)) := by
    -- Multiplication by `e` is a projection of `N` onto `P`.
    let r : N →ₗ[k] P.restrictScalars k := (Algebra.lsmul k k N e).codRestrict _ fun n ↦
      hP.mpr (by rw [Algebra.lsmul_coe, smul_smul, hidem.eq])
    have hr : r ∘ₗ (P.restrictScalars k).subtype = .id :=
      LinearMap.ext fun p ↦ Subtype.ext (hP.mp p.property)
    refine Function.LeftInverse.injective (g := r.rTensor (H ⊗[k] H)) fun x ↦ ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
      LinearMap.id_apply]
  let := submoduleComodule P hstab hinj
  have := submodule P hstab hinj
  let i : Comodule.Hom k H P N :=
    { toLinearMap := P.subtype.restrictScalars k
      map_coact := LinearMap.ext fun x ↦ (coact_subtype P hstab hinj x).symm }
  let := Comodule.Corestrict (M := N) f.toCoalgHom
  let := Comodule.Corestrict (M := P) f.toCoalgHom
  let π' : Comodule.Hom k B P V := π.comp (Comodule.corestrictHom f.toCoalgHom i)
  have hπ' : IsFiberProjection q π'.toLinearMap :=
    hπ.comp_subtype_torsionBy hidem (apply_one_sub_eq_zero hI)
  have h := bijOn_fixedSubcomodule_of_isFiberProjection hfs hf
    (fun a ha p ↦ Subtype.ext (smul_eq_zero_of_orbitAlgHom_eq_zero hI ha (hP.mp p.property))) π' hπ'
  have hi (p : P) : (p : N) ∈ fixedSubcomodule k H N ↔ p ∈ fixedSubcomodule k H P := by
    rw [Comodule.mem_fixedSubcomodule, Comodule.mem_fixedSubcomodule, ← P.subtype_apply,
      coact_subtype P hstab hinj]
    exact (Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct hinj).eq_iff (b := p ⊗ₜ 1)
  refine ⟨fun n ⟨hn, hen⟩ ↦ h.mapsTo (x := ⟨n, hP.mpr hen⟩) ((hi _).mp hn),
    fun n ⟨hn, hen⟩ n' ⟨hn', hen'⟩ hnn' ↦ ?_, fun v hv ↦ ?_⟩
  · exact congrArg Subtype.val (h.injOn (x₁ := ⟨n, hP.mpr hen⟩) (x₂ := ⟨n', hP.mpr hen'⟩)
      ((hi _).mp hn) ((hi _).mp hn') hnn')
  · obtain ⟨p, hp, rfl⟩ := h.surjOn hv
    exact ⟨p, ⟨(hi p).mpr hp, hP.mp p.property⟩, rfl⟩

/-- **The generalized eigenspace at an open and closed orbit.** Let the orbit of `q` be the open and
closed subscheme `e = 1`, for an invariant idempotent `e`, and let `V` be the fibre at `q` of a
relative Hopf module `N`. Evaluation at `q` is an isomorphism from the generalized eigenspace of
`A^G` in the invariants of `N`, for the character `a ↦ q a`, to the invariants of the stabilizer of
`q` in `V`. -/
noncomputable def maxGenCharSpaceFiberEquiv :
    (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a) ≃ₗ[k] fixedSubcomodule k B V :=
  letI := Comodule.Corestrict (M := N) f.toCoalgHom
  haveI h := bijOn_setOf_smul_eq he hidem hI hfs hf π hπ
  haveI hmem (n : (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a)) :=
    And.intro n.val.property ((mem_maxGenCharSpace_iff he hidem hI).mp n.property)
  .ofBijective ((π.toLinearMap ∘ₗ (fixedSubcomodule k H N).toSubmodule.subtype ∘ₗ
      ((fixedAction k H A N).maxGenCharSpace (fun a ↦ q a)).subtype).codRestrict
        (fixedSubcomodule k B V).toSubmodule fun n ↦ h.mapsTo (hmem n))
    ⟨fun n n' hn ↦ Subtype.ext <| Subtype.ext <|
        h.injOn (hmem n) (hmem n') (congrArg Subtype.val hn), fun v ↦ by
      obtain ⟨n, ⟨hn, hen⟩, hnv⟩ := h.surjOn v.property
      exact ⟨⟨⟨n, hn⟩, (mem_maxGenCharSpace_iff he hidem hI).mpr hen⟩, Subtype.ext hnv⟩⟩

/-- The isomorphism `maxGenCharSpaceFiberEquiv` is the projection to the fibre. -/
@[simp]
theorem coe_maxGenCharSpaceFiberEquiv_apply
    (n : (fixedAction k H A N).maxGenCharSpace (fun a ↦ q a)) :
    (maxGenCharSpaceFiberEquiv he hidem hI hfs hf π hπ n : V) = π (n : fixedSubcomodule k H N) :=
  (rfl)

/-- The inverse of `maxGenCharSpaceFiberEquiv` lifts an invariant vector of the fibre to an
invariant of `N` that is supported on the orbit. -/
@[simp]
theorem apply_maxGenCharSpaceFiberEquiv_symm (v : fixedSubcomodule k B V) :
    π ((maxGenCharSpaceFiberEquiv he hidem hI hfs hf π hπ).symm v : fixedSubcomodule k H N) =
      v := by
  rw [← coe_maxGenCharSpaceFiberEquiv_apply he hidem hI hfs hf π hπ, LinearEquiv.apply_symm_apply]

end Eigenspace

section Tensor

variable {k H A M W : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [IsRelativeHopfModule k H A M] [AddCommGroup W] [Module k W] [Comodule k H W]

attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

/-- **Equivariant points preserve the generalized eigenspaces of the invariant functions.** Let
`Spec H` act on `W` through `p : H' → H`. The action on `(M ⊗[k] W)^G` of an equivariant point
`x : H' → A` of `Spec H'` maps each generalized eigenspace of `A^G` into itself. -/
theorem tensorPointsRepresentation_mem_maxGenCharSpace {H' : Type*} [Semiring H'] [Bialgebra k H']
    [Comodule k H' W] {p : H' →ₐ[k] H}
    (hW : ∀ w : W, coact (R := k) (C := H) w =
      p.toLinearMap.lTensor W (coact (R := k) (C := H') w))
    {x : WithConv (H' →ₐ[k] A)} (hx : x ∈ ComoduleAlgebra.equivariantPoints p)
    {χ : ComoduleAlgebra.coinvariants k H A → k} {z : fixedSubcomodule k H (M ⊗[k] W)}
    (hz : z ∈ (fixedAction k H A (M ⊗[k] W)).maxGenCharSpace χ) :
    (⟨tensorPointsRepresentation M W x z,
      tensorPointsRepresentation_mem_fixedSubcomodule hW hx z.property⟩ :
        fixedSubcomodule k H (M ⊗[k] W)) ∈ (fixedAction k H A (M ⊗[k] W)).maxGenCharSpace χ := by
  let T : fixedSubcomodule k H (M ⊗[k] W) →ₗ[k] fixedSubcomodule k H (M ⊗[k] W) :=
    ((tensorPointsRepresentation M W x).restrictScalars k).restrict
      (p := (fixedSubcomodule k H (M ⊗[k] W)).toSubmodule)
      (q := (fixedSubcomodule k H (M ⊗[k] W)).toSubmodule) fun _ h ↦
        tensorPointsRepresentation_mem_fixedSubcomodule hW hx h
  refine AlgHom.maxGenCharSpace_le_comap (f := T) (fun a n ↦ Subtype.ext ?_) χ hz
  exact (congrArg (tensorPointsRepresentation M W x) (coe_fixedAction_apply a n)).trans <|
    (map_smul (tensorPointsRepresentation M W x) (a : A) (n : M ⊗[k] W)).trans
    (coe_fixedAction_apply a (T n)).symm

variable {q : A →ₐ[k] k} {e : A}
  (he : e ∈ ComoduleAlgebra.coinvariants k H A) (hidem : IsIdempotentElem e)
  (hI : RingHom.ker (orbitAlgHom H q : A →+* H) = Ideal.span {1 - e})
  {B V : Type*} [Ring B] [Bialgebra k B] [AddCommGroup V] [Module k V] [Comodule k B V]
  {f : H →ₐc[k] B} [Module.FaithfullyFlat (orbitAlgHom H q).range H]
  (hfs : Function.Surjective f) (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
  (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
  (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberProjection q π.toLinearMap)

variable (W) in
/-- **The generalized eigenspace of `(M ⊗ W)^G` at an open and closed orbit.** Let the orbit of `q`
be the open and closed subscheme `e = 1`, for an invariant idempotent `e`, let `V` be the fibre at
`q` of a relative Hopf module `M`, and let `W` be a representation of `Spec H`. Evaluation at `q` is
an isomorphism from the generalized eigenspace of `A^G` in the invariants of `M ⊗[k] W`, for the
character `a ↦ q a`, to the invariants of the stabilizer of `q` in `V ⊗[k] W`. -/
noncomputable def maxGenCharSpaceTensorFiberEquiv :
    letI := Comodule.Corestrict (M := W) f.toCoalgHom
    (fixedAction k H A (M ⊗[k] W)).maxGenCharSpace (fun a ↦ q a) ≃ₗ[k]
      fixedSubcomodule k B (V ⊗[k] W) :=
  letI := Comodule.Corestrict (M := W) f.toCoalgHom
  maxGenCharSpaceFiberEquiv he hidem hI hfs hf (π.rTensorCorestrict W) (by
    rw [Comodule.Hom.rTensorCorestrict_toLinearMap]
    exact hπ.rTensor W)

/-- The isomorphism `maxGenCharSpaceTensorFiberEquiv` is the projection to the fibre. -/
@[simp]
theorem coe_maxGenCharSpaceTensorFiberEquiv_apply
    (z : (fixedAction k H A (M ⊗[k] W)).maxGenCharSpace (fun a ↦ q a)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    (maxGenCharSpaceTensorFiberEquiv W he hidem hI hfs hf π hπ z : V ⊗[k] W) =
      π.toLinearMap.rTensor W (z : fixedSubcomodule k H (M ⊗[k] W)) := by
  let := Comodule.Corestrict (M := W) f.toCoalgHom
  rw [maxGenCharSpaceTensorFiberEquiv, coe_maxGenCharSpaceFiberEquiv_apply,
    Comodule.Hom.rTensorCorestrict_apply]

/-- The inverse of `maxGenCharSpaceTensorFiberEquiv` lifts an invariant of `V ⊗[k] W` to an
invariant of `M ⊗[k] W` that is supported on the orbit. -/
@[simp]
theorem rTensor_maxGenCharSpaceTensorFiberEquiv_symm
    (y : letI := Comodule.Corestrict (M := W) f.toCoalgHom; fixedSubcomodule k B (V ⊗[k] W)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    π.toLinearMap.rTensor W ((maxGenCharSpaceTensorFiberEquiv W he hidem hI hfs hf π hπ).symm y :
      fixedSubcomodule k H (M ⊗[k] W)) = y := by
  rw [← coe_maxGenCharSpaceTensorFiberEquiv_apply he hidem hI hfs hf π hπ,
    LinearEquiv.apply_symm_apply]

/-- **On the generalized eigenspace, equivariant points act through their value at `q`.** Under the
isomorphism `maxGenCharSpaceTensorFiberEquiv`, the action of an equivariant point `x` becomes the
action of the value `q ∘ x` of `x` at `q` on the factor `W` of `V ⊗[k] W`. -/
theorem coe_maxGenCharSpaceTensorFiberEquiv_tensorPointsRepresentation {H' : Type*} [Semiring H']
    [Bialgebra k H'] [Comodule k H' W] {p : H' →ₐ[k] H}
    (hW : ∀ w : W, coact (R := k) (C := H) w =
      p.toLinearMap.lTensor W (coact (R := k) (C := H') w))
    {x : WithConv (H' →ₐ[k] A)} (hx : x ∈ ComoduleAlgebra.equivariantPoints p)
    (z : (fixedAction k H A (M ⊗[k] W)).maxGenCharSpace (fun a ↦ q a)) :
    (maxGenCharSpaceTensorFiberEquiv W he hidem hI hfs hf π hπ
        ⟨_, tensorPointsRepresentation_mem_maxGenCharSpace hW hx z.property⟩ : V ⊗[k] W) =
      tensorPointsRepresentation V W (AlgHom.mapValue q x)
        (maxGenCharSpaceTensorFiberEquiv W he hidem hI hfs hf π hπ z : V ⊗[k] W) := by
  rw [coe_maxGenCharSpaceTensorFiberEquiv_apply, coe_maxGenCharSpaceTensorFiberEquiv_apply,
    Comodule.rTensor_tensorPointsRepresentation hπ.map_smul]

end Tensor

end TauCeti.IsRelativeHopfModule
