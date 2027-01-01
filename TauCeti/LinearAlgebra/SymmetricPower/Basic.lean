/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.TensorPower.Symmetric

/-!
# Functoriality of symmetric tensor powers, and the symmetrization back into the tensor power

This file equips Mathlib's symmetric tensor power with the linear map induced by a linear map of
the underlying modules, and the linear equivalence induced by a linear equivalence. It proves the
expected action on pure tensors, identity law, composition law, and homogeneity. More generally, a
semilinear map over a homomorphism of commutative semirings induces a semilinear map of symmetric
powers, of which the linear case is a specialization. For `f : M → S ⊗[R] M`, `m ↦ 1 ⊗ₜ m`, this is
the map to the symmetric power of the scalar extension. The file also records
that a symmetric power indexed by a finite type is finitely generated when its underlying module
is, and that it is spanned by the pure symmetric tensors of elements of any spanning family.

It then builds the map back, `SymmetricPower.toTensorPower : Sym[R] ι M →ₗ[R] ⨂[R] (_ : ι), M`,
for a finite index type. The **symmetrization** `∑_σ σ` of the tensor power is constant on the
fibres of the quotient map `SymmetricPower.mk`, because reindexing a pure tensor only permutes the
terms of that sum, so it descends to the symmetric power; `toTensorPower` is that descent. It is
the exact counterpart of Mathlib's `exteriorPower.toTensorPower`, and it takes a pure symmetric
tensor to the sum of the pure tensors over all orderings of its factors.

Composing back the other way multiplies by the order of the permutation group: `mk ∘ toTensorPower`
is `(card ι)!`, because each of the `(card ι)!` reorderings becomes the same symmetric tensor
again. So as soon as multiplication by `(card ι)!` is injective on the symmetric power -- for
instance when `(card ι)!` is a unit, as over a `ℚ`-algebra -- the symmetrization is injective, and
it identifies the symmetric power with the image of the symmetrization operator inside the tensor
power. That is the statement a Young symmetrizer of a one-row shape consumes.

## Main definitions

* `SymmetricPower.mapₛₗ` is the semilinear map induced on a symmetric tensor power by a semilinear
  map.
* `SymmetricPower.map` is the linear map induced on a symmetric tensor power by a linear map.
* `SymmetricPower.congr` is the linear equivalence induced by a linear equivalence.
* `SymmetricPower.toTensorPower` is the symmetrization, from the symmetric power back into the
  tensor power.

## Main results

* `SymmetricPower.mk_tprod`: the class of a pure tensor is the pure symmetric tensor.
* `SymmetricPower.map_smul_eq_pow_smul`: scaling a linear map by `c` scales the induced map by
  `c ^ card ι`.
* `SymmetricPower.ext`: linear maps out of a symmetric power are determined by pure tensors.
* `LinearMap.apply_mem_of_forall_symmetricPower_tprod`: a linear map out of a symmetric power
  lands in a submodule once every pure tensor does.
* `SymmetricPower.span_tprod_comp_eq_top_of_span_eq_top`: the pure symmetric tensors of elements
  of a spanning family span the symmetric power.
* `SymmetricPower.toTensorPower_tprod`: the symmetrization of a pure symmetric tensor is the sum
  of the pure tensors over all orderings of its factors.
* `SymmetricPower.mk_comp_toTensorPower`: composing the symmetrization with the quotient map is
  multiplication by `(card ι)!`.
* `SymmetricPower.toTensorPower_injective`: the symmetrization is injective once multiplication
  by `(card ι)!` is injective on the symmetric power, for instance when `(card ι)!` is a unit.
* `SymmetricPower.range_toTensorPower`: its image is the image of the symmetrization operator on
  the tensor power.
* `SymmetricPower.toTensorPower_comp_map`: the symmetrization is natural in the module.

## References

The quotient construction of `SymmetricPower`, including `SymmetricPower.mk` and
`SymmetricPower.tprod`, is from Kenny Lau's
`Mathlib.LinearAlgebra.TensorPower.Symmetric`.
-/

public section

open scoped TensorProduct

universe u v w

variable {R : Type u} {ι : Type w} {M : Type v}

namespace SymmetricPower

variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- The class of a pure tensor in the symmetric power is the pure symmetric tensor. -/
@[simp]
theorem mk_tprod (m : ι → M) : mk R ι M (⨂ₜ[R] i, m i) = ⨂ₛ[R] i, m i := by
  rw [tprod, LinearMap.compMultilinearMap_apply]

/-- A linear map out of a symmetric power is determined by its values on pure symmetric
tensors. -/
@[ext]
theorem ext {g h : Sym[R] ι M →ₗ[R] N}
    (hgh : ∀ m : ι → M, g (⨂ₛ[R] i, m i) = h (⨂ₛ[R] i, m i)) : g = h :=
  LinearMap.ext_on_range (span_tprod_eq_top R ι M) hgh

/-- A linear map sends every symmetric tensor into a submodule if it does so on pure tensors. -/
theorem _root_.LinearMap.apply_mem_of_forall_symmetricPower_tprod (f : Sym[R] ι M →ₗ[R] N)
    (p : Submodule R N) (h : ∀ m : ι → M, f (⨂ₛ[R] i, m i) ∈ p) (x : Sym[R] ι M) : f x ∈ p := by
  have hle : Submodule.span R (Set.range (tprod R)) ≤ p.comap f :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun m => Submodule.mem_comap.2 (h m))
  exact hle (span_tprod_eq_top R ι M ▸ Submodule.mem_top)

section Semilinear

variable {R' R'' M' M'' : Type*} [CommSemiring R'] [CommSemiring R''] [AddCommMonoid M']
  [AddCommMonoid M''] [Module R' M'] [Module R'' M''] {a : R →+* R'}

private theorem mapₛₗ_rel (f : M →ₛₗ[a] M') :
    addConGen (Rel R ι M) ≤
      AddCon.ker ((mk R' ι M').toAddMonoidHom.comp
        (PiTensorProduct.map fun _ : ι => f).toAddMonoidHom) := by
  apply AddCon.addConGen_le.2
  intro x y h
  cases h with
  | perm e m =>
      apply (AddCon.ker_rel _).2
      simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        PiTensorProduct.map_tprod, tprod, LinearMap.compMultilinearMap_apply,
        Function.comp_apply] using (tprod_equiv (R := R') e (f ∘ m)).symm

/-- For a homomorphism `a : R →+* R'` of commutative semirings, an `a`-semilinear map `f : M → M'`
induces an `a`-semilinear map on every symmetric tensor power, applying `f` to each factor. -/
noncomputable def mapₛₗ (f : M →ₛₗ[a] M') : Sym[R] ι M →ₛₗ[a] Sym[R'] ι M' where
  toFun :=
    (addConGen (Rel R ι M)).lift
      ((mk R' ι M').toAddMonoidHom.comp
        (PiTensorProduct.map fun _ : ι => f).toAddMonoidHom)
      (mapₛₗ_rel f)
  map_add' := map_add _
  map_smul' r x := AddCon.induction_on x fun x =>
    congrArg (mk R' ι M') ((PiTensorProduct.map fun _ : ι => f).map_smulₛₗ r x)

/-- The semilinear map on symmetric powers commutes with the quotient map from the tensor power. -/
@[simp]
theorem mapₛₗ_mk (f : M →ₛₗ[a] M') (x : ⨂[R] (_ : ι), M) :
    mapₛₗ f (mk R ι M x) = mk R' ι M' (PiTensorProduct.map (fun _ : ι => f) x) :=
  AddCon.lift_mk' (mapₛₗ_rel f) x

/-- The semilinear map induced on symmetric powers applies `f` to each factor of a pure symmetric
tensor. -/
@[simp]
theorem mapₛₗ_tprod (f : M →ₛₗ[a] M') (m : ι → M) :
    mapₛₗ f (⨂ₛ[R] i, m i) = ⨂ₛ[R'] i, f (m i) := by
  simp only [tprod, LinearMap.compMultilinearMap_apply, mapₛₗ_mk,
    PiTensorProduct.map_tprod]

/-- The map induced by a composite of semilinear maps is the composite of the induced maps. -/
theorem mapₛₗ_comp {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    mapₛₗ (ι := ι) (g ∘ₛₗ f) = mapₛₗ g ∘ₛₗ mapₛₗ f :=
  LinearMap.ext_on_range (span_tprod_eq_top R ι M) fun m ↦ by simp

end Semilinear

/-- A linear map induces a linear map on every symmetric tensor power. -/
noncomputable def map (f : M →ₗ[R] N) : Sym[R] ι M →ₗ[R] Sym[R] ι N :=
  mapₛₗ f

/-- For a linear map, the induced semilinear map is `SymmetricPower.map`. -/
@[simp]
theorem mapₛₗ_linearMap (f : M →ₗ[R] N) : mapₛₗ (ι := ι) f = map f :=
  (rfl)

/-- The map on symmetric powers commutes with the quotient map from the tensor power. -/
@[simp]
theorem map_mk (f : M →ₗ[R] N) (x : ⨂[R] (_ : ι), M) :
    map f (mk R ι M x) = mk R ι N (PiTensorProduct.map (fun _ : ι => f) x) :=
  mapₛₗ_mk f x

/-- The map induced on symmetric powers sends a pure tensor to the tensor of the images. -/
@[simp]
theorem map_tprod (f : M →ₗ[R] N) (m : ι → M) :
    map f (⨂ₛ[R] i, m i) = ⨂ₛ[R] i, f (m i) :=
  mapₛₗ_tprod f m

/-- The map induced by the identity is the identity on the symmetric power. -/
@[simp]
theorem map_id :
    map (ι := ι) (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  ext m
  simp

/-- Symmetric powers preserve composition of linear maps. -/
@[simp]
theorem map_comp {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map (ι := ι) (g.comp f) = (map (ι := ι) g).comp (map (ι := ι) f) := by
  ext m
  simp

/-- Scaling a linear map by `c` scales the induced map on the symmetric power by `c ^ card ι`. -/
@[simp]
theorem map_smul_eq_pow_smul [Fintype ι] (c : R) (f : M →ₗ[R] N) :
    map (ι := ι) (c • f) = c ^ Fintype.card ι • map (ι := ι) f := by
  ext m
  simpa using (tprod R).map_smul_univ (fun _ ↦ c) fun i ↦ f (m i)

/-- A linear equivalence induces a linear equivalence on every symmetric tensor power. -/
noncomputable def congr (e : M ≃ₗ[R] N) : Sym[R] ι M ≃ₗ[R] Sym[R] ι N :=
  LinearEquiv.ofLinearMap (map e.toLinearMap) (map e.symm.toLinearMap)
    (by rw [← map_comp, e.comp_symm, map_id]) (by rw [← map_comp, e.symm_comp, map_id])

@[simp]
theorem congr_toLinearMap (e : M ≃ₗ[R] N) : (congr (ι := ι) e).toLinearMap = map e.toLinearMap :=
  (rfl)

@[simp]
theorem congr_symm (e : M ≃ₗ[R] N) : (congr (ι := ι) e).symm = congr e.symm :=
  (rfl)

/-- The equivalence induced by the identity is the identity on the symmetric power. -/
@[simp]
theorem congr_refl : congr (ι := ι) (LinearEquiv.refl R M) = LinearEquiv.refl R _ :=
  LinearEquiv.toLinearMap_injective map_id

/-- Symmetric powers preserve composition of linear equivalences. -/
@[simp]
theorem congr_trans {P : Type*} [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    congr (ι := ι) (e.trans f) = (congr e).trans (congr f) :=
  LinearEquiv.toLinearMap_injective (map_comp e.toLinearMap f.toLinearMap)

/-- The induced equivalence sends a pure tensor to the tensor of the images. -/
@[simp]
theorem congr_tprod (e : M ≃ₗ[R] N) (m : ι → M) :
    congr e (⨂ₛ[R] i, m i) = ⨂ₛ[R] i, e (m i) :=
  map_tprod e.toLinearMap m

/-- A symmetric power indexed by a finite type is finitely generated when the underlying module
is finitely generated. -/
noncomputable instance finite [Finite ι] [Module.Finite R M] : Module.Finite R (Sym[R] ι M) :=
  Module.Finite.of_surjective (mk R ι M) (LinearMap.range_eq_top.mp (range_mk R ι M))

/-- The pure symmetric tensors of elements of a spanning family span the symmetric power. -/
theorem span_tprod_comp_eq_top_of_span_eq_top [Finite ι] {κ : Type*} {s : κ → M}
    (hs : Submodule.span R (Set.range s) = ⊤) :
    Submodule.span R (Set.range fun r : ι → κ ↦ ⨂ₛ[R] i, s (r i)) = ⊤ := by
  simp only [tprod, LinearMap.compMultilinearMap_apply]
  rw [Set.range_comp' (mk R ι M), Submodule.span_image,
    PiTensorProduct.submodule_span_eq_top fun _ ↦ hs, Submodule.map_top, range_mk]

/-! ### The symmetrization back into the tensor power -/

section Symmetrization

variable [Fintype ι] [DecidableEq ι]

variable (R ι M) in
/-- The symmetrization operator `∑_σ σ` on the tensor power, permuting the tensor factors. -/
private noncomputable def symmetrizer : (⨂[R] (_ : ι), M) →ₗ[R] ⨂[R] (_ : ι), M :=
  ∑ σ : Equiv.Perm ι, (PiTensorProduct.reindex R (fun _ : ι => M) σ).toLinearMap

private theorem symmetrizer_tprod (m : ι → M) :
    symmetrizer R ι M (⨂ₜ[R] i, m i) = ∑ σ : Equiv.Perm ι, ⨂ₜ[R] i, m (σ i) := by
  rw [symmetrizer, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm ι)) _ _ fun σ => ?_
  simp

private theorem symmetrizer_rel :
    addConGen (Rel R ι M) ≤ AddCon.ker (symmetrizer R ι M).toAddMonoidHom := by
  apply AddCon.addConGen_le.2
  intro x y h
  cases h with
  | perm e m =>
      refine (AddCon.ker_rel _).2 ?_
      simp only [LinearMap.toAddMonoidHom_coe, symmetrizer_tprod]
      exact Fintype.sum_bijective (e⁻¹ * ·) (Group.mulLeft_bijective _) _ _ fun σ => by simp

variable (R ι M) in
/-- **The symmetrization**, from the symmetric power back into the tensor power: the descent of
the symmetrization operator `∑_σ σ` through the quotient map `SymmetricPower.mk`.

This is the counterpart of Mathlib's `exteriorPower.toTensorPower`. -/
noncomputable def toTensorPower : Sym[R] ι M →ₗ[R] ⨂[R] (_ : ι), M where
  toFun := (addConGen (Rel R ι M)).lift (symmetrizer R ι M).toAddMonoidHom symmetrizer_rel
  map_add' := map_add _
  map_smul' r x := AddCon.induction_on x fun x => (symmetrizer R ι M).map_smul r x

private theorem toTensorPower_mk' (x : ⨂[R] (_ : ι), M) :
    toTensorPower R ι M (mk R ι M x) = (symmetrizer R ι M).toAddMonoidHom x :=
  AddCon.lift_mk' (f := (symmetrizer R ι M).toAddMonoidHom) symmetrizer_rel x

/-- The symmetrization of the class of a tensor is the sum of its reindexings by all
permutations. -/
@[simp]
theorem toTensorPower_mk (x : ⨂[R] (_ : ι), M) :
    toTensorPower R ι M (mk R ι M x) =
      ∑ σ : Equiv.Perm ι, PiTensorProduct.reindex R (fun _ : ι => M) σ x := by
  simp [toTensorPower_mk', symmetrizer]

/-- The symmetrization of a pure symmetric tensor is the sum of the pure tensors over all
orderings of its factors. -/
@[simp]
theorem toTensorPower_tprod (m : ι → M) :
    toTensorPower R ι M (⨂ₛ[R] i, m i) = ∑ σ : Equiv.Perm ι, ⨂ₜ[R] i, m (σ i) := by
  rw [tprod, LinearMap.compMultilinearMap_apply, toTensorPower_mk', LinearMap.toAddMonoidHom_coe,
    symmetrizer_tprod]

private theorem toTensorPower_comp_mk :
    (toTensorPower R ι M) ∘ₗ mk R ι M =
      ∑ σ : Equiv.Perm ι, (PiTensorProduct.reindex R (fun _ : ι => M) σ).toLinearMap :=
  LinearMap.ext fun x => by simp

/-- The image of the symmetrization is the image of the symmetrization operator `∑_σ σ` on the
tensor power. -/
theorem range_toTensorPower :
    LinearMap.range (toTensorPower R ι M) =
      LinearMap.range (∑ σ : Equiv.Perm ι,
        ((PiTensorProduct.reindex R (fun _ : ι => M) σ).toLinearMap)) := by
  rw [← toTensorPower_comp_mk, LinearMap.range_comp, range_mk, Submodule.map_top]

/-- Symmetrizing and then projecting back to the symmetric power multiplies by `(card ι)!`: the
`(card ι)!` reorderings of a pure tensor all become the same symmetric tensor. -/
@[simp]
theorem mk_comp_toTensorPower :
    (mk R ι M) ∘ₗ (toTensorPower R ι M) =
      (Fintype.card ι).factorial • LinearMap.id (R := R) (M := Sym[R] ι M) := by
  ext m
  simp [Fintype.card_perm]

/-- The symmetrization is injective as soon as multiplication by `(card ι)!` is injective on the
symmetric power, for instance when `(card ι)!` is a unit in the base ring, as over a `ℚ`-algebra
(see `IsUnit.isSMulRegular`). -/
theorem toTensorPower_injective (h : IsSMulRegular (Sym[R] ι M) ((Fintype.card ι).factorial : R)) :
    Function.Injective (toTensorPower R ι M) := fun x y hxy => h <| by
  -- Projecting back with the quotient map multiplies by `(card ι)!`.
  have hxy' : ((mk R ι M) ∘ₗ toTensorPower R ι M) x = ((mk R ι M) ∘ₗ toTensorPower R ι M) y :=
    congrArg (mk R ι M) hxy
  simpa [Nat.cast_smul_eq_nsmul] using hxy'

/-- The symmetrization is natural in the module. -/
theorem toTensorPower_comp_map (f : M →ₗ[R] N) :
    (toTensorPower R ι N) ∘ₗ (map (ι := ι) f) =
      (PiTensorProduct.map fun _ : ι => f) ∘ₗ (toTensorPower R ι M) := by
  ext m
  simp

end Symmetrization

end SymmetricPower
