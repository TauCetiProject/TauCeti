/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Basic
public import TauCeti.FieldTheory.Galois.GaloisSet.Relative
public import TauCeti.FieldTheory.Galois.GaloisSet.Sum
import TauCeti.Algebra.Group.End
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Wreath Galois sets

A wreath Galois set `TauCeti.WreathGaloisSet K m n` is an action of the Galois group of
`SeparableClosure K` on `Fin n × Fin m`, given by a permutation representation with open kernel,
that maps each fibre of `Prod.fst` onto a fibre. Its image lies in the wreath product `S_m ≀ S_n`,
the stabilizer of the partition of `Fin n × Fin m` into these fibres. It is the Galois-set model
of a tower `M / L / K` of étale algebras with `L` of degree `n` over `K` and `M` of degree `m`
over `L`: the points of `Fin n` are the `K`-embeddings of `L`, and the fibre over each of them
holds the embeddings of `M` extending it. Kedlaya's and Wood's mass formulas for `S_m ≀ S_n`
count these towers.

For `m ≥ 1` the action on fibres is the **base** Galois set `TauCeti.WreathGaloisSet.base` of size
`n`, which sends `i` to the first coordinate of the image of `(i, 0)`; every point of the fibre over
`i` has its image in the same fibre (`TauCeti.WreathGaloisSet.fst_val_apply`). For `m = 1`
the base is the whole wreath Galois set (`TauCeti.WreathGaloisSet.baseEquiv`, since
`S_1 ≀ S_n = S_n`), and for `n = 1` so is the action on the only fibre
(`TauCeti.WreathGaloisSet.fiberEquiv`, since `S_m ≀ S_1 = S_m`).

The stabilizer of a base point `i` acts on its fibre as a relative Galois set
`TauCeti.WreathGaloisSet.fiber` over the finite fixed field `TauCeti.WreathGaloisSet.baseField`.
For a transitive base, inclusion of that fibre identifies its relative orbits with the full
orbits (`TauCeti.WreathGaloisSet.fiberOrbitEquiv`), preserving point stabilizers in the full
Galois group (`TauCeti.WreathGaloisSet.map_stabilizer_fiber`). This lets discriminant weights
of towers be computed from a single fibre.

Wreath Galois sets decompose like Galois sets. Two of them, over `Fin k` and `Fin l`, assemble
along a bijection `Fin k ⊕ Fin l ≃ Fin n` into their disjoint union
(`TauCeti.WreathGaloisSet.sum`), whose base is the disjoint union of the bases; conversely the
fibres over an invariant set of base labels carry a restricted wreath Galois set
(`TauCeti.WreathGaloisSet.restrict`). Together they split the wreath Galois sets in which a label
`i₀` has base orbit `s` into one with transitive base on the fibres over `s` and one on the other
fibres (`TauCeti.WreathGaloisSet.orbitSumEquiv`), the decomposition behind the orbit recursion for
wreath masses.

Only a field structure on `K` is needed here; valuations enter when assigning the counting
function of these actions.

## References

* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN 2007, rnm021, §8.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, §2.
-/

public section

noncomputable section

namespace TauCeti

universe u

/-- A **wreath Galois set** for `S_m ≀ S_n`: a permutation representation of the Galois group of
the separable closure on `Fin n × Fin m`, with open kernel in the Krull topology, that maps fibres
of `Prod.fst` to fibres. Its image lies in the wreath product `S_m ≀ S_n`, the stabilizer of the
fibre partition. -/
abbrev WreathGaloisSet (K : Type u) [Field K] (m n : ℕ) : Type u :=
  {ρ : Gal(SeparableClosure K/K) →* Equiv.Perm (Fin n × Fin m) //
    IsOpen (ρ.ker : Set Gal(SeparableClosure K/K)) ∧
      ∀ σ x y, x.1 = y.1 → (ρ σ x).1 = (ρ σ y).1}

namespace WreathGaloisSet

variable {K : Type u} [Field K] {m n : ℕ}

/-- Wreath Galois sets agree if their permutations agree at every group element and point. -/
@[ext]
theorem ext {ρ τ : WreathGaloisSet K m n} (h : ∀ σ x, ρ.val σ x = τ.val σ x) : ρ = τ :=
  Subtype.ext <| MonoidHom.ext fun σ ↦ Equiv.ext (h σ)

/-- The kernel of a wreath Galois set is open. -/
theorem isOpen_ker (ρ : WreathGaloisSet K m n) :
    IsOpen (ρ.val.ker : Set Gal(SeparableClosure K/K)) :=
  ρ.property.1

/-- A wreath Galois set maps points of one fibre into one fibre. -/
theorem fst_val_apply_eq (ρ : WreathGaloisSet K m n) (σ : Gal(SeparableClosure K/K))
    {x y : Fin n × Fin m} (h : x.1 = y.1) : (ρ.val σ x).1 = (ρ.val σ y).1 :=
  ρ.property.2 σ x y h

/-- The action on `Fin n × Fin m` associated to a wreath Galois set. Install it locally with
`letI := ρ.mulAction` to use the group-action API. -/
abbrev mulAction (ρ : WreathGaloisSet K m n) :
    MulAction Gal(SeparableClosure K/K) (Fin n × Fin m) :=
  MulAction.compHom (Fin n × Fin m) ρ.val

/-- The associated action evaluates the permutation representation. -/
@[simp]
theorem smul_def (ρ : WreathGaloisSet K m n) (σ : Gal(SeparableClosure K/K))
    (x : Fin n × Fin m) : letI := ρ.mulAction; σ • x = ρ.val σ x :=
  (rfl)

variable (K m n) in
/-- The trivial wreath Galois set, in which the Galois group fixes every point. It is the Galois
set of the split tower `K^(n × m) / K^n / K`. -/
def trivial : WreathGaloisSet K m n :=
  ⟨1, by simp, fun _ _ _ h ↦ h⟩

instance : Inhabited (WreathGaloisSet K m n) := ⟨trivial K m n⟩

/-- The trivial wreath Galois set fixes every point. -/
@[simp]
theorem trivial_val_apply (σ : Gal(SeparableClosure K/K)) (x : Fin n × Fin m) :
    (trivial K m n).val σ x = x :=
  (rfl)

/-- On an empty or one-point set there is only one wreath Galois set; in particular for `n = 0`
or `m = 0`. -/
instance [Subsingleton (Fin n × Fin m)] : Subsingleton (WreathGaloisSet K m n) :=
  ⟨fun _ _ ↦ ext fun _ _ ↦ Subsingleton.elim _ _⟩

instance [Subsingleton (Fin n × Fin m)] : Unique (WreathGaloisSet K m n) where
  uniq _ := Subsingleton.elim _ _

section Base

variable [NeZero m]

/-- If `σ * τ = 1`, following `τ` and then `σ` on fibres returns every fibre to itself. -/
private theorem fst_val_apply_fst_val_apply (ρ : WreathGaloisSet K m n)
    {σ τ : Gal(SeparableClosure K/K)} (h : σ * τ = 1) (i : Fin n) :
    (ρ.val σ ((ρ.val τ (i, 0)).1, 0)).1 = i := by
  rw [ρ.fst_val_apply_eq σ (x := ((ρ.val τ (i, 0)).1, 0)) (y := ρ.val τ (i, 0)) rfl,
    ← Equiv.Perm.mul_apply, ← map_mul, h]
  simp

/-- The **base** of a wreath Galois set: the Galois set of size `n` by which it permutes the
fibres, sending `i` to the first coordinate of the image of `(i, 0)`. Its kernel contains the
kernel of the wreath Galois set, so it is open. -/
def base (ρ : WreathGaloisSet K m n) : GaloisSet K n where
  val :=
    { toFun σ :=
        { toFun i := (ρ.val σ (i, 0)).1
          invFun i := (ρ.val σ⁻¹ (i, 0)).1
          left_inv := ρ.fst_val_apply_fst_val_apply (inv_mul_cancel σ)
          right_inv := ρ.fst_val_apply_fst_val_apply (mul_inv_cancel σ) }
      map_one' := Equiv.ext fun i ↦ by simp
      map_mul' σ τ := Equiv.ext fun i ↦ by
        simp only [map_mul, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        exact ρ.fst_val_apply_eq σ rfl }
  property := Subgroup.isOpen_mono (H₁ := ρ.val.ker)
    (fun σ hσ ↦ by
      rw [MonoidHom.mem_ker] at hσ ⊢
      ext i
      simp [hσ])
    ρ.isOpen_ker

/-- The base permutation of `σ` sends `i` to the fibre containing the image of `(i, 0)`. -/
theorem base_val_apply (ρ : WreathGaloisSet K m n) (σ : Gal(SeparableClosure K/K)) (i : Fin n) :
    ρ.base.val σ i = (ρ.val σ (i, 0)).1 :=
  (rfl)

/-- The image of any point lies in the fibre given by the base: `Prod.fst` is equivariant from a
wreath Galois set to its base. -/
@[simp]
theorem fst_val_apply (ρ : WreathGaloisSet K m n) (σ : Gal(SeparableClosure K/K))
    (x : Fin n × Fin m) : (ρ.val σ x).1 = ρ.base.val σ x.1 :=
  ρ.fst_val_apply_eq σ rfl

/-- The trivial wreath Galois set has the trivial base. -/
@[simp]
theorem base_trivial : (trivial K m n).base = GaloisSet.trivial K n :=
  GaloisSet.ext fun _ _ ↦ by simp [base_val_apply]

end Base

/-- For `m = 1` the fibres are points and `S_1 ≀ S_n = S_n`: a wreath Galois set is determined
by its base, and every Galois set of size `n` is a base. -/
def baseEquiv : WreathGaloisSet K 1 n ≃ GaloisSet K n where
  toFun ρ := ρ.base
  invFun τ :=
    ⟨(Equiv.prodUnique (Fin n) (Fin 1)).symm.permCongrHom.toMonoidHom.comp τ.val,
      by simpa using τ.property, fun σ x y h ↦ by simp [Equiv.permCongr_apply, h]⟩
  left_inv ρ := by
    refine ext fun σ x ↦ Prod.ext ?_ (Subsingleton.elim _ _)
    simp [Equiv.permCongr_apply]
  right_inv τ := by
    ext σ i
    simp [base_val_apply, Equiv.permCongr_apply]

/-- The Galois set corresponding to a wreath Galois set with `m = 1` is its base. -/
@[simp]
theorem baseEquiv_apply (ρ : WreathGaloisSet K 1 n) : baseEquiv ρ = ρ.base :=
  (rfl)

/-- The wreath Galois set with `m = 1` corresponding to a Galois set acts on the first
coordinate. -/
@[simp]
theorem baseEquiv_symm_val_apply (τ : GaloisSet K n) (σ : Gal(SeparableClosure K/K))
    (x : Fin n × Fin 1) : (baseEquiv.symm τ).val σ x = (τ.val σ x.1, x.2) := by
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  simp [baseEquiv, Equiv.permCongr_apply]

/-- The base of the wreath Galois set with `m = 1` corresponding to a Galois set is that Galois
set. -/
@[simp]
theorem base_baseEquiv_symm (τ : GaloisSet K n) : (baseEquiv.symm τ).base = τ :=
  baseEquiv.apply_symm_apply τ

/-- For `n = 1` there is a single fibre and `S_m ≀ S_1 = S_m`: a wreath Galois set is its action
on that fibre, and every Galois set of size `m` arises. -/
def fiberEquiv : WreathGaloisSet K m 1 ≃ GaloisSet K m where
  toFun ρ :=
    ⟨(Equiv.uniqueProd (Fin m) (Fin 1)).permCongrHom.toMonoidHom.comp ρ.val,
      by simpa using ρ.isOpen_ker⟩
  invFun τ :=
    ⟨(Equiv.uniqueProd (Fin m) (Fin 1)).symm.permCongrHom.toMonoidHom.comp τ.val,
      by simpa using τ.property, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  left_inv ρ := by
    refine ext fun σ ⟨i, j⟩ ↦ Prod.ext (Subsingleton.elim _ _) ?_
    obtain rfl := Subsingleton.elim i 0
    simp [Equiv.permCongr_apply]
  right_inv τ := by
    ext σ i
    simp [Equiv.permCongr_apply]

/-- The Galois set corresponding to a wreath Galois set with `n = 1` is its action on the second
coordinate. -/
@[simp]
theorem fiberEquiv_val_apply (ρ : WreathGaloisSet K m 1) (σ : Gal(SeparableClosure K/K))
    (j : Fin m) : (fiberEquiv ρ).val σ j = (ρ.val σ (0, j)).2 := by
  simp [fiberEquiv, Equiv.permCongr_apply, Subsingleton.elim default (0 : Fin 1)]

/-- The wreath Galois set with `n = 1` corresponding to a Galois set acts on the second
coordinate. -/
@[simp]
theorem fiberEquiv_symm_val_apply (τ : GaloisSet K m) (σ : Gal(SeparableClosure K/K))
    (x : Fin 1 × Fin m) : (fiberEquiv.symm τ).val σ x = (x.1, τ.val σ x.2) := by
  refine Prod.ext (Subsingleton.elim _ _) ?_
  simp [fiberEquiv, Equiv.permCongr_apply]

section Fiber

variable [NeZero m]

/-- The finite subextension fixed by the stabilizer of a base point. For a tower of étale
algebras, it is the field factor of the base algebra corresponding to that point's orbit. -/
def baseField (ρ : WreathGaloisSet K m n) (i : Fin n) :
    IntermediateField K (SeparableClosure K) :=
  letI := ρ.base.mulAction
  IntermediateField.fixedField (MulAction.stabilizer Gal(SeparableClosure K/K) i)

/-- The base field is the fixed field of the base point stabilizer. -/
theorem baseField_def (ρ : WreathGaloisSet K m n) (i : Fin n) :
    ρ.baseField i = (letI := ρ.base.mulAction
      IntermediateField.fixedField (MulAction.stabilizer Gal(SeparableClosure K/K) i)) :=
  (rfl)

/-- The base field of a point is finite over the ground field. -/
instance finiteDimensional_baseField (ρ : WreathGaloisSet K m n) (i : Fin n) :
    FiniteDimensional K (ρ.baseField i) :=
  ρ.base.finiteDimensional_fixedField_stabilizer i

/-- An automorphism fixes the base field exactly when it fixes the chosen base point. -/
@[simp high] -- Apply before the generic `IntermediateField.mem_fixingSubgroup_iff`.
theorem mem_fixingSubgroup_baseField (ρ : WreathGaloisSet K m n) (i : Fin n)
    (σ : Gal(SeparableClosure K/K)) :
    σ ∈ (ρ.baseField i).fixingSubgroup ↔ ρ.base.val σ i = i := by
  let := ρ.base.mulAction
  rw [baseField, ρ.base.fixingSubgroup_fixedField_stabilizer]
  rfl

/-- An automorphism fixing the base field maps the chosen fibre to itself. -/
theorem fst_val_apply_of_mem_fixingSubgroup (ρ : WreathGaloisSet K m n) (i : Fin n)
    (σ : (ρ.baseField i).fixingSubgroup) (j : Fin m) :
    (ρ.val σ.val (i, j)).1 = i := by
  rw [fst_val_apply]
  exact (ρ.mem_fixingSubgroup_baseField i σ.val).mp σ.property

private theorem snd_val_inv_val (ρ : WreathGaloisSet K m n) (i : Fin n)
    (σ : (ρ.baseField i).fixingSubgroup) (j : Fin m) :
    (ρ.val σ.val⁻¹ (i, (ρ.val σ.val (i, j)).2)).2 = j := by
  have h : (i, (ρ.val σ.val (i, j)).2) = ρ.val σ.val (i, j) :=
    Prod.ext (ρ.fst_val_apply_of_mem_fixingSubgroup i σ j).symm rfl
  simp [h]

/-- The action on the fibre over `i`, as a Galois set over the field fixed by its base
stabilizer. The permutation of a group element is the second coordinate of its action. -/
def fiber (ρ : WreathGaloisSet K m n) (i : Fin n) : RelativeGaloisSet (ρ.baseField i) m where
  val :=
    { toFun σ :=
        { toFun j := (ρ.val σ.val (i, j)).2
          invFun j := (ρ.val σ.val⁻¹ (i, j)).2
          left_inv := ρ.snd_val_inv_val i σ
          right_inv := by
            intro j
            simpa using ρ.snd_val_inv_val i σ⁻¹ j }
      map_one' := Equiv.ext fun j ↦ by simp
      map_mul' σ τ := by
        apply Equiv.ext
        intro j
        have h : (i, (ρ.val τ.val (i, j)).2) = ρ.val τ.val (i, j) :=
          Prod.ext (ρ.fst_val_apply_of_mem_fixingSubgroup i τ j).symm rfl
        simpa using congrArg (fun x : Fin n × Fin m ↦ x.2)
          (congrArg (ρ.val σ.val) h).symm }
  property := by
    apply Subgroup.isOpen_mono
      (H₁ := ρ.val.ker.comap (ρ.baseField i).fixingSubgroup.subtype)
    · intro σ hσ
      simp only [Subgroup.mem_comap, MonoidHom.mem_ker, Subgroup.subtype_apply] at hσ
      rw [MonoidHom.mem_ker]
      apply Equiv.ext
      intro j
      simp [hσ]
    · exact ρ.isOpen_ker.preimage continuous_subtypeVal

/-- Evaluation of the relative fibre action. -/
@[simp]
theorem fiber_val_apply (ρ : WreathGaloisSet K m n) (i : Fin n)
    (σ : (ρ.baseField i).fixingSubgroup) (j : Fin m) :
    (ρ.fiber i).val σ j = (ρ.val σ.val (i, j)).2 :=
  (rfl)

/-- Inclusion of the chosen fibre intertwines its action with the full action. -/
theorem val_apply_fiber (ρ : WreathGaloisSet K m n) (i : Fin n)
    (σ : (ρ.baseField i).fixingSubgroup) (j : Fin m) :
    ρ.val σ.val (i, j) = (i, (ρ.fiber i).val σ j) :=
  Prod.ext (ρ.fst_val_apply_of_mem_fixingSubgroup i σ j) rfl

/-- The stabilizer of a fibre point, included in the full Galois group, is the stabilizer of
that point in the full wreath action. -/
theorem map_stabilizer_fiber (ρ : WreathGaloisSet K m n) (i : Fin n) (j : Fin m) :
    letI := ρ.mulAction
    letI := (ρ.fiber i).mulAction
    (MulAction.stabilizer (ρ.baseField i).fixingSubgroup j).map
        (ρ.baseField i).fixingSubgroup.subtype =
      MulAction.stabilizer Gal(SeparableClosure K/K) (i, j) := by
  let := ρ.mulAction
  let := (ρ.fiber i).mulAction
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hτ' : (ρ.fiber i).val τ j = j := hτ
    simpa only [MulAction.mem_stabilizer_iff, smul_def, Subgroup.subtype_apply,
      val_apply_fiber, Prod.mk.injEq, true_and] using hτ'
  · intro hσ
    have hpair : ρ.val σ (i, j) = (i, j) := hσ
    have hbase : ρ.base.val σ i = i := by
      simpa using congrArg Prod.fst hpair
    refine ⟨⟨σ, (ρ.mem_fixingSubgroup_baseField i σ).mpr hbase⟩, ?_, rfl⟩
    exact congrArg Prod.snd hpair

/-- The map on orbit spaces induced by inclusion of one fibre in the full wreath action. -/
def fiberOrbitMap (ρ : WreathGaloisSet K m n) (i : Fin n) :
    (letI := (ρ.fiber i).mulAction
    MulAction.orbitRel.Quotient (ρ.baseField i).fixingSubgroup (Fin m)) →
      (letI := ρ.mulAction
      MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) :=
  letI := (ρ.fiber i).mulAction
  letI := ρ.mulAction
  MulActionHom.orbitRelQuotientMap
    (σ := (ρ.baseField i).fixingSubgroup.subtype)
    ⟨fun j ↦ (i, j), fun σ j ↦ (ρ.val_apply_fiber i σ j).symm⟩

/-- A fibre orbit maps to the full orbit of the same point. -/
@[simp]
theorem fiberOrbitMap_mk (ρ : WreathGaloisSet K m n) (i : Fin n) (j : Fin m) :
    letI := (ρ.fiber i).mulAction
    letI := ρ.mulAction
    ρ.fiberOrbitMap i (Quotient.mk'' j) = Quotient.mk'' (i, j) :=
  letI := (ρ.fiber i).mulAction
  letI := ρ.mulAction
  MulActionHom.orbitRelQuotientMap_mk _ j

/-- Two fibre orbits that meet the same full orbit are equal. -/
theorem fiberOrbitMap_injective (ρ : WreathGaloisSet K m n) (i : Fin n) :
    Function.Injective (ρ.fiberOrbitMap i) := by
  let := (ρ.fiber i).mulAction
  let := ρ.mulAction
  intro a b hab
  induction a using Quotient.inductionOn with | h j =>
  induction b using Quotient.inductionOn with | h k =>
  rw [fiberOrbitMap_mk, fiberOrbitMap_mk] at hab
  obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hab)
  have hpair : ρ.val σ (i, k) = (i, j) := hσ
  have hbase : ρ.base.val σ i = i := by
    simpa using congrArg Prod.fst hpair
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    ⟨⟨σ, (ρ.mem_fixingSubgroup_baseField i σ).mpr hbase⟩, congrArg Prod.snd hpair⟩)

/-- When the base is transitive, every full orbit meets the fibre over any chosen point. -/
theorem fiberOrbitMap_surjective (ρ : WreathGaloisSet K m n) (hρ : ρ.base.IsTransitive)
    (i : Fin n) : Function.Surjective (ρ.fiberOrbitMap i) := by
  let := (ρ.fiber i).mulAction
  let := ρ.mulAction
  intro a
  induction a using Quotient.inductionOn with | h x =>
  obtain ⟨σ, hσ⟩ := (GaloisSet.isTransitive_iff _).mp hρ x.1 i
  refine ⟨Quotient.mk'' (ρ.val σ x).2, ?_⟩
  rw [fiberOrbitMap_mk]
  have hx : (i, (ρ.val σ x).2) = ρ.val σ x := Prod.ext (by simpa using hσ.symm) rfl
  rw [hx]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- For a transitive base, inclusion of a fibre identifies its relative orbits with the full
orbits. The Galois group on the fibre is the fixing subgroup of its base field. -/
def fiberOrbitEquiv (ρ : WreathGaloisSet K m n) (hρ : ρ.base.IsTransitive) (i : Fin n) :
    (letI := (ρ.fiber i).mulAction
    MulAction.orbitRel.Quotient (ρ.baseField i).fixingSubgroup (Fin m)) ≃
      (letI := ρ.mulAction
      MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) :=
  Equiv.ofBijective (ρ.fiberOrbitMap i)
    ⟨ρ.fiberOrbitMap_injective i, ρ.fiberOrbitMap_surjective hρ i⟩

/-- The orbit equivalence sends the relative orbit of `j` to the full orbit of `(i, j)`. -/
@[simp]
theorem fiberOrbitEquiv_mk (ρ : WreathGaloisSet K m n) (hρ : ρ.base.IsTransitive)
    (i : Fin n) (j : Fin m) :
    letI := (ρ.fiber i).mulAction
    letI := ρ.mulAction
    ρ.fiberOrbitEquiv hρ i (Quotient.mk'' j) = Quotient.mk'' (i, j) :=
  ρ.fiberOrbitMap_mk i j

end Fiber

section Decomposition

variable {k l : ℕ}

/-! ### Disjoint unions and restrictions of wreath Galois sets -/

/-- The disjoint union of two wreath Galois sets along a bijection `Fin k ⊕ Fin l ≃ Fin n` of
their bases: the fibre over `e (Sum.inl i)` is acted on through `ρ₁` and the fibre over
`e (Sum.inr j)` through `ρ₂`. -/
def sum (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l) (e : Fin k ⊕ Fin l ≃ Fin n) :
    WreathGaloisSet K m n :=
  ⟨((Equiv.sumProdDistrib (Fin k) (Fin l) (Fin m)).symm.trans
        (e.prodCongr (Equiv.refl (Fin m)))).permCongrHom.toMonoidHom.comp
      ((Equiv.Perm.sumCongrHom _ _).comp (ρ₁.val.prod ρ₂.val)), by
    rw [MonoidHom.ker_comp_of_injective _ _ (Equiv.permCongrHom _).injective,
      MonoidHom.ker_comp_of_injective _ _ Equiv.Perm.sumCongrHom_injective,
      MonoidHom.ker_prod]
    exact ρ₁.isOpen_ker.inter ρ₂.isOpen_ker, by
    rintro σ ⟨i, a⟩ ⟨i', b⟩ (rfl : i = i')
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · simp [Equiv.permCongr_apply, ρ₁.fst_val_apply_eq σ (x := (i, a)) (y := (i, b)) rfl]
    · simp [Equiv.permCongr_apply, ρ₂.fst_val_apply_eq σ (x := (i, a)) (y := (i, b)) rfl]⟩

/-- On the fibre over a label of the left summand, `sum` acts through `ρ₁`. -/
@[simp]
theorem sum_val_apply_inl (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l)
    (e : Fin k ⊕ Fin l ≃ Fin n) (σ : Gal(SeparableClosure K/K)) (i : Fin k) (a : Fin m) :
    (sum ρ₁ ρ₂ e).val σ (e (.inl i), a) = (e (.inl (ρ₁.val σ (i, a)).1), (ρ₁.val σ (i, a)).2) := by
  simp [sum, Equiv.permCongr_apply]

/-- On the fibre over a label of the right summand, `sum` acts through `ρ₂`. -/
@[simp]
theorem sum_val_apply_inr (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l)
    (e : Fin k ⊕ Fin l ≃ Fin n) (σ : Gal(SeparableClosure K/K)) (j : Fin l) (a : Fin m) :
    (sum ρ₁ ρ₂ e).val σ (e (.inr j), a) = (e (.inr (ρ₂.val σ (j, a)).1), (ρ₂.val σ (j, a)).2) := by
  simp [sum, Equiv.permCongr_apply]

/-- Restrict a wreath Galois set to the fibres over an invariant predicate `p` on its base,
transported to `Fin k × Fin m` along a bijection `e` of `Fin k` with the support of `p`. -/
def restrict (ρ : WreathGaloisSet K m n) {p : Fin n → Prop}
    (hp : ∀ σ x, p (ρ.val σ x).1 ↔ p x.1) (e : Fin k ≃ {i : Fin n // p i}) :
    WreathGaloisSet K m k :=
  ⟨((e.prodCongr (Equiv.refl (Fin m))).trans
        Equiv.prodSubtypeFstEquivSubtypeProd.symm).symm.permCongrHom.toMonoidHom.comp
      (ρ.val.subtypePerm (fun x : Fin n × Fin m ↦ p x.1) hp), by
    refine Subgroup.isOpen_mono (H₁ := ρ.val.ker) (fun σ hσ ↦ ?_) ρ.isOpen_ker
    rw [MonoidHom.mem_ker] at hσ ⊢
    simp only [MonoidHom.comp_apply, MonoidHom.subtypePerm_apply, hσ]
    exact (congrArg _ (Equiv.Perm.subtypePerm_one _)).trans (map_one _), by
    rintro σ ⟨i, a⟩ ⟨i', b⟩ (rfl : i = i')
    simp [Equiv.permCongr_apply, Equiv.prodSubtypeFstEquivSubtypeProd,
      ρ.fst_val_apply_eq σ (x := ((e i : Fin n), a)) (y := ((e i : Fin n), b)) rfl]⟩

/-- The permutation of a restricted wreath Galois set transports the action of `ρ` on the fibres
over `p` along `e`. -/
@[simp]
theorem restrict_val_apply (ρ : WreathGaloisSet K m n) {p : Fin n → Prop}
    (hp : ∀ σ x, p (ρ.val σ x).1 ↔ p x.1) (e : Fin k ≃ {i : Fin n // p i})
    (σ : Gal(SeparableClosure K/K)) (x : Fin k × Fin m) :
    (ρ.restrict hp e).val σ x =
      (e.symm ⟨(ρ.val σ ((e x.1 : Fin n), x.2)).1, (hp σ _).2 (e x.1).property⟩,
        (ρ.val σ ((e x.1 : Fin n), x.2)).2) := by
  simp [restrict, Equiv.permCongr_apply,
    Equiv.prodSubtypeFstEquivSubtypeProd]

/-- Embedding a restricted wreath Galois set back into `Fin n × Fin m` along `e` intertwines the
actions. -/
theorem coe_apply_restrict_val_apply (ρ : WreathGaloisSet K m n) {p : Fin n → Prop}
    (hp : ∀ σ x, p (ρ.val σ x).1 ↔ p x.1) (e : Fin k ≃ {i : Fin n // p i})
    (σ : Gal(SeparableClosure K/K)) (x : Fin k × Fin m) :
    (((e ((ρ.restrict hp e).val σ x).1 : Fin n)), ((ρ.restrict hp e).val σ x).2) =
      ρ.val σ ((e x.1 : Fin n), x.2) := by
  simp

/-- A disjoint union along `Equiv.sumCompl p` preserves the fibres over `p`. -/
private theorem sum_sumCompl_mem_iff {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin k ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {i : Fin n // ¬ p i})
    (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l) (σ : Gal(SeparableClosure K/K))
    (x : Fin n × Fin m) :
    p ((sum ρ₁ ρ₂ ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p))).val σ x).1 ↔ p x.1 := by
  set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
  obtain ⟨i, a⟩ := x
  obtain ⟨i | i, rfl⟩ := e.surjective i
  · rw [sum_val_apply_inl]
    simpa [e] using iff_of_true (e₁ _).property (e₁ i).property
  · rw [sum_val_apply_inr]
    simpa [e] using iff_of_false (e₂ _).property (e₂ i).property

/-- Decompose the wreath Galois sets whose base preserves a decidable predicate `p` into a wreath
Galois set over `Fin k` (labelling `{i // p i}` via `e₁`) and one over `Fin l` (labelling
`{i // ¬ p i}` via `e₂`). -/
def sumComplEquiv {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin k ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {i : Fin n // ¬ p i}) :
    WreathGaloisSet K m k × WreathGaloisSet K m l ≃
      {ρ : WreathGaloisSet K m n // ∀ σ x, p (ρ.val σ x).1 ↔ p x.1} where
  toFun q := ⟨sum q.1 q.2 _, sum_sumCompl_mem_iff e₁ e₂ q.1 q.2⟩
  invFun ρ :=
    (ρ.val.restrict ρ.property e₁, ρ.val.restrict (fun σ x ↦ not_congr (ρ.property σ x)) e₂)
  left_inv := by
    rintro ⟨ρ₁, ρ₂⟩
    set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
    have hp := sum_sumCompl_mem_iff e₁ e₂ ρ₁ ρ₂
    refine Prod.ext (ext fun σ x ↦ ?_) (ext fun σ x ↦ ?_)
    · have h := coe_apply_restrict_val_apply (sum ρ₁ ρ₂ e) hp e₁ σ x
      have he : ((e₁ x.1 : {i // p i}) : Fin n) = e (.inl x.1) := by simp [e]
      rw [he, sum_val_apply_inl, Prod.ext_iff] at h
      exact Prod.ext (e₁.injective (Subtype.ext (h.1.trans (by simp [e])))) h.2
    · have h := coe_apply_restrict_val_apply (sum ρ₁ ρ₂ e) (fun σ x ↦ not_congr (hp σ x)) e₂ σ x
      have he : ((e₂ x.1 : {i // ¬ p i}) : Fin n) = e (.inr x.1) := by simp [e]
      rw [he, sum_val_apply_inr, Prod.ext_iff] at h
      exact Prod.ext (e₂.injective (Subtype.ext (h.1.trans (by simp [e])))) h.2
  right_inv := by
    rintro ⟨ρ, hp⟩
    set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
    refine Subtype.ext (ext fun σ ⟨i, a⟩ ↦ ?_)
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [sum_val_apply_inl]
      simp [e]
    · rw [sum_val_apply_inr]
      simp [e]

/-- The forward direction of `sumComplEquiv` is `WreathGaloisSet.sum` along `Equiv.sumCompl p`. -/
@[simp]
theorem coe_sumComplEquiv_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin k ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {i : Fin n // ¬ p i})
    (q : WreathGaloisSet K m k × WreathGaloisSet K m l) :
    (sumComplEquiv e₁ e₂ q : WreathGaloisSet K m n) =
      sum q.1 q.2 ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)) :=
  (rfl)

/-- The first component of `sumComplEquiv.symm` restricts along `e₁`. -/
@[simp]
theorem fst_sumComplEquiv_symm_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin k ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {i : Fin n // ¬ p i})
    (ρ : {ρ : WreathGaloisSet K m n // ∀ σ x, p (ρ.val σ x).1 ↔ p x.1}) :
    ((sumComplEquiv e₁ e₂).symm ρ).1 = ρ.val.restrict ρ.property e₁ :=
  (rfl)

/-- The second component of `sumComplEquiv.symm` restricts along `e₂`. -/
@[simp]
theorem snd_sumComplEquiv_symm_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin k ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {i : Fin n // ¬ p i})
    (ρ : {ρ : WreathGaloisSet K m n // ∀ σ x, p (ρ.val σ x).1 ↔ p x.1}) :
    ((sumComplEquiv e₁ e₂).symm ρ).2 =
      ρ.val.restrict (fun σ x ↦ not_congr (ρ.property σ x)) e₂ :=
  (rfl)

section DecompositionBase

variable [NeZero m]

/-- The base of a disjoint union of wreath Galois sets is the disjoint union of their bases. -/
@[simp]
theorem base_sum (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l)
    (e : Fin k ⊕ Fin l ≃ Fin n) : (sum ρ₁ ρ₂ e).base = GaloisSet.sum ρ₁.base ρ₂.base e :=
  GaloisSet.ext fun σ i ↦ by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;>
      simp only [base_val_apply, sum_val_apply_inl, sum_val_apply_inr,
        GaloisSet.sum_val_apply_inl, GaloisSet.sum_val_apply_inr]

/-- The base of a restricted wreath Galois set is the restriction of the base. -/
@[simp]
theorem base_restrict (ρ : WreathGaloisSet K m n) {p : Fin n → Prop}
    (hp : ∀ σ x, p (ρ.val σ x).1 ↔ p x.1) (e : Fin k ≃ {i : Fin n // p i}) :
    (ρ.restrict hp e).base = ρ.base.restrict (fun σ i ↦ by simpa using hp σ (i, 0)) e :=
  GaloisSet.ext fun σ i ↦ by
    rw [GaloisSet.restrict_val_apply, Equiv.eq_symm_apply, base_val_apply]
    exact Subtype.ext congr($(coe_apply_restrict_val_apply ρ hp e σ (i, 0)).1)

/-- Any set equal to a base orbit is invariant under a wreath Galois set, fibre by fibre. -/
theorem fst_val_apply_mem_iff_of_orbit_eq {ρ : WreathGaloisSet K m n} {i₀ : Fin n}
    {s : Set (Fin n)}
    (hs : letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s)
    (σ : Gal(SeparableClosure K/K)) (x : Fin n × Fin m) :
    (ρ.val σ x).1 ∈ s ↔ x.1 ∈ s := by
  rw [fst_val_apply]
  exact GaloisSet.val_apply_mem_iff_of_orbit_eq hs σ x.1

/-- Decompose the wreath Galois sets in which a base label `i₀` has base orbit `s` into a wreath
Galois set with transitive base over `Fin k` (labelling `s` via `e₁`) and a wreath Galois set over
`Fin l` (labelling the complement via `e₂`). -/
def orbitSumEquiv {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin k ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s}) :
    {ρ₁ : WreathGaloisSet K m k // ρ₁.base.IsTransitive} × WreathGaloisSet K m l ≃
      {ρ : WreathGaloisSet K m n //
        letI := ρ.base.mulAction
        MulAction.orbit Gal(SeparableClosure K/K) i₀ = s} :=
  (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
    ((sumComplEquiv e₁ e₂).subtypeEquiv fun q ↦ by
      rw [coe_sumComplEquiv_apply, base_sum]
      exact GaloisSet.isTransitive_iff_orbit_sum_sumCompl_eq hi₀ e₁ e₂ _ _)).trans
    (Equiv.subtypeSubtypeEquivSubtype fun {_} horb ↦ fst_val_apply_mem_iff_of_orbit_eq horb)

/-- The forward direction of `orbitSumEquiv` is `WreathGaloisSet.sum` along the induced bijection
`Fin k ⊕ Fin l ≃ Fin n`. -/
@[simp]
theorem coe_orbitSumEquiv_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin k ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (q : {ρ₁ : WreathGaloisSet K m k // ρ₁.base.IsTransitive} × WreathGaloisSet K m l) :
    (orbitSumEquiv hi₀ e₁ e₂ q : WreathGaloisSet K m n) =
      sum q.1.val q.2 ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s))) :=
  coe_sumComplEquiv_apply e₁ e₂ (q.1.val, q.2)

/-- The first component of `orbitSumEquiv.symm` restricts to the fibres over `s` along `e₁`. -/
@[simp]
theorem coe_fst_orbitSumEquiv_symm_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin k ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (ρ : {ρ : WreathGaloisSet K m n //
      letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s}) :
    (((orbitSumEquiv hi₀ e₁ e₂).symm ρ).1 : WreathGaloisSet K m k) =
      ρ.val.restrict (fst_val_apply_mem_iff_of_orbit_eq ρ.property) e₁ :=
  fst_sumComplEquiv_symm_apply e₁ e₂ ⟨ρ.val, fst_val_apply_mem_iff_of_orbit_eq ρ.property⟩

/-- The second component of `orbitSumEquiv.symm` restricts to the other fibres along `e₂`. -/
@[simp]
theorem snd_orbitSumEquiv_symm_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin k ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (ρ : {ρ : WreathGaloisSet K m n //
      letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s}) :
    ((orbitSumEquiv hi₀ e₁ e₂).symm ρ).2 =
      ρ.val.restrict
        (fun σ x ↦ not_congr (fst_val_apply_mem_iff_of_orbit_eq ρ.property σ x)) e₂ :=
  snd_sumComplEquiv_symm_apply e₁ e₂ ⟨ρ.val, fst_val_apply_mem_iff_of_orbit_eq ρ.property⟩

end DecompositionBase

end Decomposition

end WreathGaloisSet

end TauCeti
