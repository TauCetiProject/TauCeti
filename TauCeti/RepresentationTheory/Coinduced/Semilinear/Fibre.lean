/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Basic

/-!
# Fibres of semilinear modules at points, and induction from a fibre

Let `A` be a commutative `k`-algebra with an action of a group `G` by `k`-algebra automorphisms,
and let `V` be an `A`-module with a semilinear action of `G`,
`g • (a • v) = (g • a) • (g • v)`. A *point* of `A` is a `k`-algebra map `ψ : A →ₐ[k] k`; the
points form the set `Σ_A`, on which `G` acts on the right by precomposition
(`AlgHom.mulActionMulOpposite`), and `G_ψ = AlgHom.stabilizer G ψ` is the stabilizer of `ψ`.

The *fibre* of `V` at `ψ` is the extension of scalars `V_ψ = κ(ψ) ⊗_A V` along the residue ring
`κ(ψ) = A ⧸ ker ψ`, which `ψ` identifies with `k` (`Ideal.quotientKerAlgEquivOfSurjective`); so
`V_ψ` is the module `k ⊗_{A,ψ} V`. The stabilizer `G_ψ` acts on `κ(ψ)`, trivially, as the action
induced from `A` (`AlgHom.stabilizer_smul_mk`), and hence on `V_ψ` diagonally. The map
`v ↦ 1 ⊗ v` is the `A`-linear, `G_ψ`-equivariant map `AlgHom.toFibre ψ V : V → V_ψ`. It is
surjective with kernel `(ker ψ) • V` (`AlgHom.toFibre_eq_zero_iff`).

Call `A` *split* when it is the algebra of `k`-valued functions on finitely many points: the set
`Σ_A` is finite and evaluation `A → (Σ_A → k)`, `a ↦ (ψ a)_ψ`, is bijective. For a field `k`
this says that `A ≅ kⁿ` as `k`-algebras: then `Σ_A` is finite by `Finite.algHom` and evaluation is
bijective by `Algebra.IsFiniteSplit.pi_id_bijective`. The primitive idempotents of a split algebra
decompose every `A`-module into its fibres:

* `AlgHom.pi_toFibre_bijective`: `V ≅ ∏_{ψ ∈ Σ_A} V_ψ`, by `v ↦ (1 ⊗ v)_ψ`;
* `AlgHom.coindFibre_bijective`: if moreover `G` acts transitively on `Σ_A`, then for every point
  `ψ` the map `v ↦ (g ↦ 1 ⊗ g • v)` is a `G`-equivariant isomorphism of semilinear modules from
  `V` onto the module `Ind_{G_ψ}^G V_ψ` of functions `f : G → V_ψ` with `f (h * g) = h • f g`
  for `h ∈ G_ψ` (`TauCeti.SemilinearCoind`), on which `A` acts by `(a • f) g = (g • a) • f g`.

On an orbit of `G` on `Σ_A` this is the description of a module over a split algebra as an
induced representation: for a finite-dimensional commutative `ℚ_p`-algebra `A` with a
continuous action of a profinite group `G`, and a continuous representation `V` of `G` that is a
compatible `A`-module, the stabilizers are open subgroups of finite index and `V` is induced from
the representation `V_ψ` of `G_ψ`.

## Main definitions

* `AlgHom.Fibre ψ V`: the fibre `κ(ψ) ⊗_A V` of `V` at a point `ψ`.
* `AlgHom.toFibre ψ V`: the map `V → κ(ψ) ⊗_A V`, `v ↦ 1 ⊗ v`, to the fibre at a point `ψ`.
* `AlgHom.coindFibre G ψ V`: the `G`-equivariant map `V → Ind_{G_ψ}^G (κ(ψ) ⊗_A V)`,
  `v ↦ (g ↦ 1 ⊗ g • v)`.

## Main results

* `AlgHom.toFibre_surjective`, `AlgHom.toFibre_eq_zero_iff`: the map to a fibre is surjective
  with kernel `(ker ψ) • V`.
* `AlgHom.toFibre_smul_eq_algebraMap_smul`: the map to the fibre at `ψ` is semilinear along `ψ`.
* `AlgHom.toFibre_smul`: the map to the fibre at `ψ` is `G_ψ`-equivariant.
* `AlgHom.pi_toFibre_bijective`: a module over a split algebra is the product of its fibres.
* `AlgHom.coindFibre_bijective`: a semilinear module over a split algebra on whose points `G`
  acts transitively is induced from its fibre at any point.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Example 4.5 and §6.1.
-/

public section

open TauCeti

namespace AlgHom

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section Residue

variable {G : Type*} [Group G] [MulSemiringAction G A] [SMulCommClass G k A] (ψ : A →ₐ[k] k)

/-- The stabilizer `G_ψ` of a point `ψ` acts on the residue ring `κ(ψ) = A ⧸ ker ψ` trivially.
This is the action induced from `A` (`AlgHom.stabilizer_smul_mk`), and under the
identification `κ(ψ) ≅ k` by `ψ` it is the trivial action on `k`. -/
instance : MulSemiringAction (ψ.stabilizer G) (A ⧸ RingHom.ker (ψ : A →+* k)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The stabilizer of a point acts trivially on its residue ring. -/
@[simp]
theorem stabilizer_smul_residue (g : ψ.stabilizer G) (x : A ⧸ RingHom.ker (ψ : A →+* k)) :
    g • x = x :=
  (rfl)

/-- The action of the stabilizer of a point on its residue ring is induced from `A`. -/
theorem stabilizer_smul_mk (g : ψ.stabilizer G) (a : A) :
    g • Ideal.Quotient.mk (RingHom.ker (ψ : A →+* k)) a =
      Ideal.Quotient.mk (RingHom.ker (ψ : A →+* k)) (g • a) :=
  Ideal.Quotient.eq.2 <| by simp [RingHom.mem_ker]

/-- The structure map `A → κ(ψ)` is equivariant for the stabilizer of `ψ`. -/
instance : SMulDistribClass (ψ.stabilizer G) A (A ⧸ RingHom.ker (ψ : A →+* k)) where
  smul_distrib_smul g a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [stabilizer_smul_residue, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [← stabilizer_smul_mk, stabilizer_smul_residue]

end Residue

section Fibre

variable (ψ : A →ₐ[k] k) (V : Type*) [AddCommGroup V] [Module A V]

/-- The **fibre** `κ(ψ) ⊗_A V` of an `A`-module `V` at a point `ψ` of `A`: the extension of scalars
along the residue ring `κ(ψ) = A ⧸ ker ψ`, which `ψ` identifies with `k`. It is a module over
`κ(ψ)` and, through `A → κ(ψ)`, over `A`, and the stabilizer of `ψ` acts on it diagonally when
`G` acts semilinearly on `V`. -/
abbrev Fibre : Type _ :=
  SemilinearTensor A (A ⧸ RingHom.ker (ψ : A →+* k)) V

/-- The map `v ↦ 1 ⊗ v` from an `A`-module `V` to its **fibre** `κ(ψ) ⊗_A V` at a point `ψ` of
`A`, where `κ(ψ) = A ⧸ ker ψ` is identified with `k` by `ψ`. -/
noncomputable def toFibre : V →ₗ[A] ψ.Fibre V :=
  SemilinearTensor.mk A (A ⧸ RingHom.ker (ψ : A →+* k)) V 1

variable {V}

@[simp]
theorem toFibre_apply (v : V) : ψ.toFibre V v = SemilinearTensor.tmul A 1 v :=
  SemilinearTensor.mk_apply A 1 v

/-- The map to the fibre followed by Mathlib's identification `κ(ψ) ⊗_A V ≅ V ⧸ (ker ψ) • V` is
the quotient map. -/
theorem quotTensorEquivQuotSMul_equiv_toFibre (v : V) :
    TensorProduct.quotTensorEquivQuotSMul V (RingHom.ker (ψ : A →+* k))
        (SemilinearTensor.equiv A (A ⧸ RingHom.ker (ψ : A →+* k)) V A (ψ.toFibre V v)) =
      Submodule.Quotient.mk v := by
  simp

variable (V) in
/-- Every element of the fibre `κ(ψ) ⊗_A V` is of the form `1 ⊗ v`. -/
theorem toFibre_surjective : Function.Surjective (ψ.toFibre V) := by
  intro z
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    (TensorProduct.quotTensorEquivQuotSMul V (RingHom.ker (ψ : A →+* k))
      (SemilinearTensor.equiv A (A ⧸ RingHom.ker (ψ : A →+* k)) V A z))
  refine ⟨v, (SemilinearTensor.equiv A (A ⧸ RingHom.ker (ψ : A →+* k)) V A).injective ?_⟩
  exact (TensorProduct.quotTensorEquivQuotSMul V (RingHom.ker (ψ : A →+* k))).injective
    ((quotTensorEquivQuotSMul_equiv_toFibre ψ v).trans hv)

/-- The kernel of the map to the fibre at `ψ` is `(ker ψ) • V`. -/
theorem toFibre_eq_zero_iff {v : V} :
    ψ.toFibre V v = 0 ↔ v ∈ RingHom.ker (ψ : A →+* k) • (⊤ : Submodule A V) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← quotTensorEquivQuotSMul_equiv_toFibre,
    LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- An element of `A` acts on the fibre at `ψ` through its value under `ψ`. -/
theorem smul_fibre_eq_algebraMap_smul (a : A) (z : ψ.Fibre V) :
    a • z = algebraMap k A (ψ a) • z := by
  induction z using SemilinearTensor.induction_on with
  | tmul b v =>
    rw [← SemilinearTensor.smul_tmul_left, ← SemilinearTensor.smul_tmul_left]
    congr 1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq.2 (by simp [RingHom.mem_ker, ← sub_mul])
  | add z z' hz hz' => rw [smul_add, smul_add, hz, hz']

/-- The map to the fibre at `ψ` is semilinear along `ψ`. -/
theorem toFibre_smul_eq_algebraMap_smul (a : A) (v : V) :
    ψ.toFibre V (a • v) = algebraMap k A (ψ a) • ψ.toFibre V v := by
  rw [map_smul, smul_fibre_eq_algebraMap_smul]

variable {G : Type*} [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [DistribMulAction G V] [SMulDistribClass G A V]

/-- The map to the fibre at `ψ` is equivariant for the stabilizer `G_ψ` of `ψ`, acting diagonally
on the fibre. -/
theorem toFibre_smul (g : ψ.stabilizer G) (v : V) : ψ.toFibre V (g • v) = g • ψ.toFibre V v := by
  simp [Subgroup.smul_def]

end Fibre

section Split

variable {V : Type*} [AddCommGroup V] [Module A V]

variable (hA : Function.Bijective (AlgHom.pi fun ψ : A →ₐ[k] k ↦ ψ))

include hA in
/-- In a split algebra, two elements are equal if they have the same value at every point. -/
private theorem eq_of_forall_apply_eq {a b : A} (h : ∀ ψ : A →ₐ[k] k, ψ a = ψ b) : a = b :=
  hA.1 (funext h)

/-- The primitive idempotent of a split algebra at the point `ψ`: the element with value `1` at
`ψ` and `0` at every other point. -/
private noncomputable def idem (ψ : A →ₐ[k] k) : A :=
  open scoped Classical in (AlgEquiv.ofBijective _ hA).symm (Pi.single ψ 1)

open scoped Classical in
private theorem apply_idem (ψ ψ' : A →ₐ[k] k) : ψ' (idem hA ψ) = if ψ' = ψ then 1 else 0 := by
  have := congr_fun ((AlgEquiv.ofBijective _ hA).apply_symm_apply (Pi.single ψ 1)) ψ'
  rw [AlgEquiv.ofBijective_apply, AlgHom.pi_apply] at this
  rw [idem, this, Pi.single_apply]

private theorem sum_idem [Fintype (A →ₐ[k] k)] : ∑ ψ, idem hA ψ = 1 := by
  classical
  refine eq_of_forall_apply_eq hA fun ψ' ↦ ?_
  simp [map_sum, apply_idem]

/-- The idempotent at `ψ` kills `(ker ψ) • V`, hence everything that vanishes in the fibre at
`ψ`. -/
private theorem idem_smul_eq_zero {ψ : A →ₐ[k] k} {v : V} (hv : ψ.toFibre V v = 0) :
    idem hA ψ • v = 0 := by
  classical
  rw [toFibre_eq_zero_iff] at hv
  refine Submodule.smul_induction_on hv (fun a ha w _ ↦ ?_) fun x y hx hy ↦ by
    rw [smul_add, hx, hy, add_zero]
  rw [smul_smul, eq_of_forall_apply_eq hA (a := idem hA ψ * a) (b := 0) fun ψ' ↦ ?_, zero_smul]
  rw [map_mul, apply_idem, map_zero]
  split_ifs with h
  · have ha' : ψ a = 0 := by simpa using ha
    rw [h, ha', mul_zero]
  · rw [zero_mul]

open scoped Classical in
/-- The image in the fibre at `ψ'` of the multiple `idem ψ • w` of a vector `w` by the idempotent
at `ψ` is that of `w` if `ψ' = ψ`, and zero otherwise. -/
private theorem toFibre_idem_smul (ψ ψ' : A →ₐ[k] k) (w : V) :
    ψ'.toFibre V (idem hA ψ • w) = if ψ' = ψ then ψ'.toFibre V w else 0 := by
  rw [toFibre_smul_eq_algebraMap_smul, apply_idem]
  split_ifs <;> simp

variable [_root_.Finite (A →ₐ[k] k)]

include hA in
/-- **A module over a split algebra is the product of its fibres**: if `Σ_A` is finite and
evaluation `A → (Σ_A → k)` is bijective, then `v ↦ (1 ⊗ v)_ψ` is an isomorphism from `V` onto
`∏_{ψ ∈ Σ_A} κ(ψ) ⊗_A V`. -/
theorem pi_toFibre_bijective :
    Function.Bijective (LinearMap.pi fun ψ : A →ₐ[k] k ↦ ψ.toFibre V) := by
  classical
  have := Fintype.ofFinite (A →ₐ[k] k)
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun z ↦ ?_⟩
  · rw [← one_smul A v, ← sum_idem hA, Finset.sum_smul]
    exact Finset.sum_eq_zero fun ψ _ ↦ idem_smul_eq_zero hA (congr_fun hv ψ)
  · choose w hw using fun ψ ↦ toFibre_surjective ψ V (z ψ)
    refine ⟨∑ ψ, idem hA ψ • w ψ, funext fun ψ' ↦ ?_⟩
    rw [LinearMap.pi_apply, map_sum]
    simp only [toFibre_idem_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw]

end Split

section Induction

variable {G : Type*} [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  (ψ : A →ₐ[k] k) (V : Type*) [AddCommGroup V] [Module A V] [DistribMulAction G V]
  [SMulDistribClass G A V]

variable (G) in
/-- The `G`-equivariant map `v ↦ (g ↦ 1 ⊗ g • v)` from a semilinear `G`-module `V` over `A` to the
module `Ind_{G_ψ}^G (κ(ψ) ⊗_A V)` induced from its fibre at a point `ψ`: the lift to the coinduced
module (`TauCeti.SemilinearCoind.lift`) of the `G_ψ`-equivariant map `AlgHom.toFibre ψ V`. -/
noncomputable def coindFibre : V →ₗ[A] SemilinearCoind A (ψ.stabilizer G) (ψ.Fibre V) :=
  SemilinearCoind.lift (ψ.toFibre V) (toFibre_smul ψ)

variable {V}

@[simp]
theorem coindFibre_apply_apply (v : V) (g : G) :
    coindFibre G ψ V v g = ψ.toFibre V (g • v) := by
  simp [coindFibre]

/-- The map to the module induced from a fibre is `G`-equivariant. -/
theorem coindFibre_smul (g : G) (v : V) : coindFibre G ψ V (g • v) = g • coindFibre G ψ V v :=
  SemilinearCoind.lift_smul (H := ψ.stabilizer G) _ _ g v

variable (hA : Function.Bijective (AlgHom.pi fun ψ : A →ₐ[k] k ↦ ψ))

/-- Translating by `g` the idempotent at the point `ψ ∘ g` gives the idempotent at `ψ`. -/
private theorem smul_idem {ψ ψ' : A →ₐ[k] k} {g : G} (hg : MulOpposite.op g • ψ = ψ') :
    g • idem hA ψ' = idem hA ψ := by
  classical
  refine eq_of_forall_apply_eq hA fun ψ'' ↦ ?_
  rw [← AlgHom.op_smul_apply, apply_idem, apply_idem, ← hg, smul_left_cancel_iff]

variable [_root_.Finite (A →ₐ[k] k)] [MulAction.IsPretransitive Gᵐᵒᵖ (A →ₐ[k] k)]

include hA in
/-- A vector vanishes if all its translates vanish in the fibre at `ψ`, when `G` acts transitively
on the points of a split algebra. -/
private theorem eq_zero_of_forall_toFibre_smul_eq_zero {v : V}
    (hv : ∀ g : G, ψ.toFibre V (g • v) = 0) : v = 0 := by
  classical
  have := Fintype.ofFinite (A →ₐ[k] k)
  rw [← one_smul A v, ← sum_idem hA, Finset.sum_smul]
  refine Finset.sum_eq_zero fun ψ' _ ↦ ?_
  -- The translate of `idem ψ' • v` by an element `g` with `ψ' = ψ ∘ g` is `idem ψ • (g • v)`.
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Gᵐᵒᵖ ψ ψ'
  rw [← smul_eq_zero_iff_eq g.unop, smul_distrib_smul, smul_idem hA (g := g.unop) hg]
  exact idem_smul_eq_zero hA (hv g.unop)

include hA in
/-- **A module over a split algebra is induced from any of its fibres** when `G` acts transitively
on the points: if `Σ_A` is finite, evaluation `A → (Σ_A → k)` is bijective and `G` acts
transitively on `Σ_A`, then `v ↦ (g ↦ 1 ⊗ g • v)` is a `G`-equivariant isomorphism from `V` onto
`Ind_{G_ψ}^G (κ(ψ) ⊗_A V)`. -/
theorem coindFibre_bijective : Function.Bijective (coindFibre G ψ V) := by
  classical
  have := Fintype.ofFinite (A →ₐ[k] k)
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦
    eq_zero_of_forall_toFibre_smul_eq_zero ψ hA fun g ↦ by simpa using congr($hv g), fun f ↦ ?_⟩
  -- For every point `ψ'` choose `γ ψ'` with `ψ' = ψ ∘ γ ψ'` and lift `f (γ ψ')` to `w ψ'`. Then
  -- `v = ∑ idem ψ' • ((γ ψ')⁻¹ • w ψ')` is a preimage: at `g`, only the term at `ψ ∘ g` survives.
  have hex (ψ' : A →ₐ[k] k) : ∃ g : G, MulOpposite.op g • ψ = ψ' :=
    let ⟨x, hx⟩ := MulAction.exists_smul_eq Gᵐᵒᵖ ψ ψ'
    ⟨x.unop, hx⟩
  choose γ hγ using hex
  choose w hw using fun ψ' ↦ toFibre_surjective ψ V (f (γ ψ'))
  refine ⟨∑ ψ', idem hA ψ' • ((γ ψ')⁻¹ • w ψ'), SemilinearCoind.ext fun g ↦ ?_⟩
  obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁, MulOpposite.op g • ψ = ψ₁ := ⟨_, rfl⟩
  have hmem : g * (γ ψ₁)⁻¹ ∈ ψ.stabilizer G := by
    refine AlgHom.mem_stabilizer_iff.2 fun a ↦ ?_
    have h := congr($(hγ ψ₁) ((γ ψ₁)⁻¹ • a))
    rw [AlgHom.op_smul_apply, smul_inv_smul] at h
    rw [mul_smul, ← AlgHom.op_smul_apply g ψ, hψ₁, h]
  rw [coindFibre_apply_apply, Finset.smul_sum, map_sum, Finset.sum_eq_single ψ₁ (fun ψ' _ h ↦ by
    rw [smul_distrib_smul, toFibre_smul_eq_algebraMap_smul, ← AlgHom.op_smul_apply, hψ₁,
      apply_idem, ite_eq_right (Ne.symm h), map_zero, zero_smul]) (by simp)]
  rw [smul_distrib_smul, toFibre_smul_eq_algebraMap_smul, ← AlgHom.op_smul_apply, hψ₁, apply_idem,
    ite_eq_left rfl, map_one, one_smul, smul_smul]
  calc ψ.toFibre V ((g * (γ ψ₁)⁻¹) • w ψ₁)
      = (⟨_, hmem⟩ : ψ.stabilizer G) • ψ.toFibre V (w ψ₁) := toFibre_smul ψ ⟨_, hmem⟩ _
    _ = f g := by rw [hw, ← SemilinearCoind.map_mul_left, Subgroup.coe_mk, inv_mul_cancel_right]

end Induction

end AlgHom
