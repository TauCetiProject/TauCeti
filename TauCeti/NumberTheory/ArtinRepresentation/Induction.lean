/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.Restriction
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.FrobeniusReciprocity

/-!
# Induction of Artin representations from a finite extension

Let `L/F` be a finite extension and `σ : L →ₐ[F] Fˢ` an `F`-embedding of `L` into the separable
closure of `F`, so that `G_L` is identified with the open subgroup
`H = (absoluteGaloisGroupExtend F L σ).range` of `G_F`, of index `[L : F]`. An Artin
representation `τ` of `L` on `W` induces an Artin representation `τ.ind σ` of `F`: its space
`TauCeti.ArtinRep.indV σ τ` consists of the continuous functions `f : G_F → W` with
`f (g * x) = τ g (f x)` for `g ∈ G_L` (read in `G_F` through the embedding), and `y ∈ G_F` acts by
right translation, `(y • f) x = f (x * y)`. It is the continuous induction
`TauCeti.ContinuousRep.ind` from the open subgroup `H`, so its space carries the supremum norm of
continuous functions on the compact group `G_F`.

The induced representation has dimension `[L : F] · dim τ` (`TauCeti.ArtinRep.finrank_ind`). For
`W ≠ 0` its kernel is the normal core in `G_F` of the image of the kernel of `τ`
(`TauCeti.ArtinRep.ker_ind`), the largest normal subgroup of `G_F` contained in it; for `W = 0` the
kernel is all of `G_F`. Induction satisfies **Frobenius reciprocity** with restriction
`TauCeti.ArtinRep.restrict`: the intertwiners from `τ.ind σ` to an Artin representation `ρ` of `F`
correspond linearly to the intertwiners from `τ` to `ρ.restrict σ`
(`TauCeti.ArtinRep.indIntertwiningMapEquiv`), so the two spaces have the same dimension
(`TauCeti.ArtinRep.finrank_intertwiningMap_ind`).

## Main definitions

* `TauCeti.ArtinRep.toRangeRep`: an Artin representation of `L` read as a jointly continuous
  representation of the image of `G_L` in `G_F`.
* `TauCeti.ArtinRep.indV`: the space of the induced representation.
* `TauCeti.ArtinRep.ind`: the induction of an Artin representation of `L` to `F`.
* `TauCeti.ArtinRep.indIntertwiningMapEquiv`: Frobenius reciprocity.

## Main results

* `TauCeti.ArtinRep.mem_indV_iff`: membership in the induced space.
* `TauCeti.ArtinRep.ind_apply_apply`: `G_F` acts on the induced space by right translation.
* `TauCeti.ArtinRep.finrank_ind`: the dimension of an induced representation.
* `TauCeti.ArtinRep.ker_ind`: the kernel of an induced representation.
* `TauCeti.ArtinRep.finrank_intertwiningMap_ind`: Frobenius reciprocity for dimensions of
  intertwiners.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§7.1–7.2 (induced representations and
  Frobenius reciprocity).
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-! ### The induced space -/

/-- An Artin representation `τ` of `L`, read as a jointly continuous representation of the image
`(absoluteGaloisGroupExtend F L σ).range` of `G_L` in `G_F`: the image of `g ∈ G_L` acts by
`τ g`. -/
def toRangeRep (τ : ArtinRep L W) :
    ContinuousRep (absoluteGaloisGroupExtend F L σ).range ℂ W :=
  τ.toContinuousRep.res (absoluteGaloisGroupExtendEquiv F L σ rfl).symm.toContinuousMonoidHom

/-- The image of `g ∈ G_L` in `G_F` acts by `τ g`. -/
@[simp]
theorem toRangeRep_apply_mk (τ : ArtinRep L W) (g : Field.absoluteGaloisGroup L) :
    τ.toRangeRep σ ⟨absoluteGaloisGroupExtend F L σ g, ⟨g, rfl⟩⟩ = τ g := by
  have h : (⟨absoluteGaloisGroupExtend F L σ g, ⟨g, rfl⟩⟩ :
      (absoluteGaloisGroupExtend F L σ).range) = absoluteGaloisGroupExtendEquiv F L σ rfl g :=
    Subtype.ext (coe_absoluteGaloisGroupExtendEquiv_apply F L σ rfl g).symm
  refine LinearMap.ext fun w ↦ ?_
  rw [h, toRangeRep, ContinuousRep.res_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom,
    ContinuousMulEquiv.symm_apply_apply]
  exact toContinuousRep_apply τ g w

/-- The **induced space** of an Artin representation `τ` of `L`: the continuous functions
`f : G_F → W` with `f (h * x) = τ' h (f x)` for `h` in the image of `G_L`, where `τ'` is `τ` read
on that image (`TauCeti.ArtinRep.toRangeRep`). -/
abbrev indV (τ : ArtinRep L W) : Submodule ℂ C(Field.absoluteGaloisGroup F, W) :=
  ContinuousRep.indV (absoluteGaloisGroupExtend F L σ).range (τ.toRangeRep σ)

/-- **Membership in the induced space**: a continuous function `f : G_F → W` lies in the induced
space exactly when `f (g * x) = τ g (f x)` for every `g ∈ G_L`, read in `G_F` through the
embedding. -/
theorem mem_indV_iff (τ : ArtinRep L W) (f : C(Field.absoluteGaloisGroup F, W)) :
    f ∈ indV σ τ ↔ ∀ (g : Field.absoluteGaloisGroup L) (x : Field.absoluteGaloisGroup F),
      f (absoluteGaloisGroupExtend F L σ g * x) = τ g (f x) := by
  rw [ContinuousRep.mem_indV]
  refine ⟨fun h g x ↦ ?_, fun h ⟨_, g, rfl⟩ x ↦ ?_⟩
  · simpa using h ⟨_, ⟨g, rfl⟩⟩ x
  · simpa using h g x

/-- The induced space is finite-dimensional, of dimension `[L : F] · dim W`
(`TauCeti.ArtinRep.finrank_ind`). -/
instance finiteDimensional_indV (τ : ArtinRep L W) : FiniteDimensional ℂ (indV σ τ) :=
  ContinuousRep.moduleFinite_indV _ (isOpen_range_absoluteGaloisGroupExtend F L σ)

/-- **The dimension of the induced space** is `[L : F] · dim W`. -/
theorem finrank_ind (τ : ArtinRep L W) :
    Module.finrank ℂ (indV σ τ) = Module.finrank F L * Module.finrank ℂ W := by
  have hT := (default : (absoluteGaloisGroupExtend F L σ).range.RightTransversal).property
  have := hT.finite_right_iff.2 inferInstance
  rw [ContinuousRep.finrank_indV _ (isOpen_range_absoluteGaloisGroupExtend F L σ) hT,
    hT.card_right, index_range_absoluteGaloisGroupExtend]

/-! ### The induced representation -/

/-- The **induction** of an Artin representation `τ` of a finite extension `L` to `F`, along an
`F`-embedding `σ : L →ₐ[F] Fˢ`: the Artin representation of `F` on the induced space
`TauCeti.ArtinRep.indV σ τ` in which `y ∈ G_F` acts by right translation,
`(y • f) x = f (x * y)`. It is the continuous induction `TauCeti.ContinuousRep.ind` from the image
of `G_L` in `G_F`. -/
def ind (τ : ArtinRep L W) : ArtinRep F (indV σ τ) :=
  ofContinuousRep (ContinuousRep.ind _ (τ.toRangeRep σ))

variable (τ : ArtinRep L W)

/-- The induced representation is the continuous induction of `τ` read on the image of `G_L`. -/
@[simp]
theorem toContinuousRep_ind :
    (τ.ind σ).toContinuousRep = ContinuousRep.ind _ (τ.toRangeRep σ) :=
  toContinuousRep_ofContinuousRep _

/-- In the induced representation, `y ∈ G_F` acts by right translation. -/
@[simp]
theorem ind_apply_apply (y : Field.absoluteGaloisGroup F) (f : indV σ τ)
    (x : Field.absoluteGaloisGroup F) :
    ((τ.ind σ y f : indV σ τ) : C(Field.absoluteGaloisGroup F, W)) x =
      (f : C(Field.absoluteGaloisGroup F, W)) (x * y) := by
  rw [ind, ofContinuousRep_apply, ContinuousRep.ind_apply_apply]

/-! ### The kernel -/

/-- An element acting trivially on the induced space lies in the image of the kernel of `τ`,
provided `W ≠ 0`: it fixes the function supported on the image of `G_L` with value `τ g w` at the
image of `g`, so it lies in that image and its preimage fixes every `w`. -/
private theorem mem_map_ker_of_mem_ker_ind [Nontrivial W] {y : Field.absoluteGaloisGroup F}
    (hy : y ∈ (τ.ind σ).ker) : y ∈ τ.ker.map (absoluteGaloisGroupExtend F L σ) := by
  have hH := isOpen_range_absoluteGaloisGroupExtend F L σ
  have key (w : W) :
      (ContinuousRep.indSingle (τ.toRangeRep σ) hH w : C(Field.absoluteGaloisGroup F, W)) y =
        w := by
    have h := congrArg (fun f : indV σ τ ↦ (f : C(Field.absoluteGaloisGroup F, W)) 1)
      (congrArg (fun T ↦ T (ContinuousRep.indSingle (τ.toRangeRep σ) hH w)) (mem_ker.1 hy))
    simp only [ind_apply_apply, one_mul, one_apply_eq_self] at h
    rw [h, ContinuousRep.indSingle_apply_of_mem _ hH w (one_mem _)]
    exact congr($(map_one (τ.toRangeRep σ)) w)
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  by_cases hm : y ∈ (absoluteGaloisGroupExtend F L σ).range
  · obtain ⟨g, rfl⟩ := hm
    refine ⟨g, mem_ker.2 (ContinuousLinearMap.ext fun w ↦ ?_), rfl⟩
    have h := key w
    rwa [ContinuousRep.indSingle_apply_of_mem _ hH w (⟨g, rfl⟩),
      toRangeRep_apply_mk] at h
  · exact (hu ((ContinuousRep.indSingle_apply_of_notMem _ hH u hm).symm.trans (key u)).symm).elim

/-- **The kernel of an induced representation**: for `W ≠ 0`, it is the normal core in `G_F` of the
image of the kernel of `τ`, the largest normal subgroup of `G_F` contained in that image. For
`W = 0` the kernel is all of `G_F` instead. -/
theorem ker_ind [Nontrivial W] :
    (τ.ind σ).ker = (τ.ker.map (absoluteGaloisGroupExtend F L σ)).normalCore := by
  refine le_antisymm (fun y hy b ↦
    mem_map_ker_of_mem_ker_ind σ τ ((τ.ind σ).normal_ker.conj_mem y hy b)) fun y hy ↦ ?_
  refine mem_ker.2 (ContinuousLinearMap.ext fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
  -- `x * y = (x * y * x⁻¹) * x`, and `x * y * x⁻¹` is the image of an element of `ker τ`.
  obtain ⟨g, hg, hgy⟩ := hy x
  have hf := (mem_indV_iff σ τ f).1 f.property g x
  rw [hgy, mem_ker.1 hg, inv_mul_cancel_right] at hf
  simpa using hf

/-! ### Frobenius reciprocity -/

variable (ρ : ArtinRep F V)

/-- Intertwiners for representations of the image of `G_L` in `G_F` are intertwiners for the
representations of `G_L` they come from. -/
private def rangeIntertwiningMapEquiv :
    (τ.toRangeRep σ).toRepresentation.IntertwiningMap
        (ρ.toContinuousRep.res
          (ContinuousMonoidHom.subgroupSubtype _)).toRepresentation ≃ₗ[ℂ]
      τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation where
  toFun φ := ⟨φ.toLinearMap, fun g ↦ LinearMap.ext fun w ↦ by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ φ ⟨_, ⟨g, rfl⟩⟩ w⟩
  invFun φ := ⟨φ.toLinearMap, fun ⟨_, g, hg⟩ ↦ LinearMap.ext fun w ↦ by
    subst hg
    simpa using Representation.IntertwiningMap.isIntertwining _ _ φ g w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Frobenius reciprocity.** The intertwiners from the induced representation `τ.ind σ` to an
Artin representation `ρ` of `F` correspond linearly to the intertwiners from `τ` to the
restriction `ρ.restrict σ`: an intertwiner `F` goes to `w ↦ F e_w`, where `e_w` is the function
supported on the image of `G_L` with value `τ g w` at the image of `g`
(`TauCeti.ContinuousRep.indSingle`). -/
def indIntertwiningMapEquiv :
    (τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation ≃ₗ[ℂ]
      τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation :=
  have : IsModuleTopology ℂ (indV σ τ) := isModuleTopologyOfFiniteDimensional
  have : IsModuleTopology ℂ W := isModuleTopologyOfFiniteDimensional
  have hind : (τ.ind σ).toRepresentation =
      (ContinuousRep.ind _ (τ.toRangeRep σ)).toRepresentation := by
    rw [← toRepresentation_toContinuousRep, toContinuousRep_ind]
  let e : (ContinuousRep.ind _ (τ.toRangeRep σ)).toRepresentation.IntertwiningMap
        ρ.toContinuousRep.toRepresentation ≃
      τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation :=
    (ContinuousRep.Hom.intertwiningMapEquiv (R := ℂ)).symm.toEquiv.trans <|
      (ContinuousRep.indResHomEquiv (isOpen_range_absoluteGaloisGroupExtend F L σ)).trans <|
        (ContinuousRep.Hom.intertwiningMapEquiv (R := ℂ)).toEquiv.trans
          (rangeIntertwiningMapEquiv σ τ ρ).toEquiv
  (Representation.Equiv.intertwiningMapCongr (.ofEq hind)
    (.ofEq (toRepresentation_toContinuousRep ρ).symm)).trans
    { e with
      map_add' := fun _ _ ↦ by ext; simp [e, rangeIntertwiningMapEquiv]
      map_smul' := fun _ _ ↦ by ext; simp [e, rangeIntertwiningMapEquiv] }

/-- Frobenius reciprocity sends an intertwiner `F` to `w ↦ F e_w`. -/
@[simp]
theorem indIntertwiningMapEquiv_apply
    (φ : (τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation) (w : W) :
    indIntertwiningMapEquiv σ τ ρ φ w =
      φ (ContinuousRep.indSingle (τ.toRangeRep σ) (isOpen_range_absoluteGaloisGroupExtend F L σ)
        w) := by
  simp [indIntertwiningMapEquiv, rangeIntertwiningMapEquiv]

/-- The inverse of Frobenius reciprocity sends an intertwiner `φ : τ → ρ.restrict σ` to
`f ↦ ∑_{x H ∈ G_F / H} ρ x (φ (f x⁻¹))`, for `H` the image of `G_L` in `G_F` and `x` the chosen
representatives of the cosets. -/
theorem indIntertwiningMapEquiv_symm_apply
    (φ : τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation) (f : indV σ τ) :
    (indIntertwiningMapEquiv σ τ ρ).symm φ f =
      ∑ᶠ q : Field.absoluteGaloisGroup F ⧸ (absoluteGaloisGroupExtend F L σ).range,
        ρ q.out (φ ((f : C(Field.absoluteGaloisGroup F, W)) q.out⁻¹)) := by
  simp [indIntertwiningMapEquiv, rangeIntertwiningMapEquiv]

/-- **Frobenius reciprocity for dimensions**: the intertwiners from `τ.ind σ` to `ρ` and those
from `τ` to `ρ.restrict σ` form spaces of the same dimension. -/
theorem finrank_intertwiningMap_ind :
    Module.finrank ℂ ((τ.ind σ).toRepresentation.IntertwiningMap ρ.toRepresentation) =
      Module.finrank ℂ (τ.toRepresentation.IntertwiningMap (ρ.restrict σ).toRepresentation) :=
  (indIntertwiningMapEquiv σ τ ρ).finrank_eq

end ArtinRep

end TauCeti
