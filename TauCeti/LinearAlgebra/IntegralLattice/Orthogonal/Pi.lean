/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

/-!
# Orthogonal sums of finite families of integral lattices

For a finite family of integral lattices `L i` in rational vector spaces `V i`, the orthogonal sum
`⊥ i, L i` is the integral lattice in `Π i, V i` whose carrier consists of the families with
`x i ∈ L i` for every `i`, and whose form is the sum of the coordinate forms,

```text
B(x, y) = ∑ i, L_i(x i, y i).
```

This is the `ι`-indexed analogue of the binary orthogonal sum
`TauCeti.IntegralLattice.orthogonalSum`, and the lattice-level counterpart of the orthogonal sum
`TauCeti.FiniteQuadraticModule.pi` of finite quadratic modules.  Unlike a coordinate power, the
summands may live in different ambient spaces: this is the shape of an orthogonal sum of root
lattices of an ordered list of Dynkin components, indexed by `Fin n`, as used in gluing
constructions of lattices.  The coordinate power `TauCeti.IntegralLattice.coordinatePower` is the
orthogonal sum of a constant family.

The orthogonal sum is nondegenerate when every summand is, and it is even, respectively positive
definite, exactly when every summand is.  Its rank is the sum of the ranks.  It is functorial in
the summands and invariant under reindexing the family, which is how a permutation of the
components of a reducible root system acts on the orthogonal sum of their root lattices.

## Main declarations

* `TauCeti.IntegralLattice.pi`: the orthogonal sum of a finite family of integral lattices, whose
  form is the orthogonal sum `LinearMap.BilinForm.pi` of the summand forms.
* `TauCeti.IntegralLattice.isEven_pi_iff`, `TauCeti.IntegralLattice.isPosDef_pi_iff`: evenness
  and positive-definiteness are detected summandwise.
* `TauCeti.IntegralLattice.finrank_pi`: the rank of the orthogonal sum is the sum of the ranks.
* `TauCeti.IntegralLattice.piSingle`, `TauCeti.IntegralLattice.piProj`: the canonical inclusions
  of the summand carriers and the projections onto them, with
  `TauCeti.IntegralLattice.integralForm_piSingle_left` computing the integral form.
* `TauCeti.IntegralLattice.Isometry.pi`: the orthogonal sum of a family of isometries.
* `TauCeti.IntegralLattice.Isometry.piCongrLeft`: the isometry `⊥ k, L (σ k) ≅ ⊥ i, L i` induced
  by an equivalence `σ : κ ≃ ι` of index types.
* `TauCeti.IntegralLattice.Isometry.piCongr`, `TauCeti.IntegralLattice.Isometry.piCongr'`: the
  isometry `⊥ i, L i ≅ ⊥ k, M k` combining an equivalence `σ : ι ≃ κ` of index types with
  summandwise isometries indexed by the source or target. It moves the summand inclusions and
  projections along `σ` (`TauCeti.IntegralLattice.Isometry.piCongr_carrierEquiv_piSingle`,
  `TauCeti.IntegralLattice.Isometry.piProj_piCongr_carrierEquiv`). It is injective in the summand
  isometries (`TauCeti.IntegralLattice.Isometry.piCongr_injective`), and for nonzero summands the
  equivalence of indices is determined by the isometry
  (`TauCeti.IntegralLattice.Isometry.eq_of_piCongr_eq`).

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §3.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
* `TauCeti/LinearAlgebra/IntegralLattice/CoordinatePower.lean`: the coordinate power `L^ι`, the
  constant-family case `pi fun _ : ι ↦ L`.
-/

public section

namespace TauCeti.IntegralLattice

universe u v w x

variable {ι : Type v} [Fintype ι] {V : ι → Type u} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℚ (V i)]
variable (L : ∀ i, IntegralLattice (V i))

/-! ## The orthogonal sum -/

/-- **The orthogonal sum of a finite family of integral lattices**: the integral lattice in
`Π i, V i` whose carrier consists of the families with `x i ∈ L i` for every `i`, with the summed
form `∑ i, L_i(x i, y i)`. -/
def pi : IntegralLattice (∀ i, V i) where
  carrier := Submodule.pi Set.univ fun i ↦ (L i).carrier
  form := LinearMap.BilinForm.pi fun i ↦ (L i).form
  isFullLattice := inferInstance
  isSymm := LinearMap.BilinForm.isSymm_pi_iff.mpr fun i ↦ (L i).isSymm
  le_dual := by
    intro x hx
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [LinearMap.BilinForm.pi_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      (L i).le_dual (hx i (Set.mem_univ i)) (y i) (hy i (Set.mem_univ i))

/-- The carrier of an orthogonal sum consists of the families with values in the summands. -/
@[simp]
theorem pi_carrier : (pi L).carrier = Submodule.pi Set.univ fun i ↦ (L i).carrier :=
  (rfl)

/-- The form of an orthogonal sum is the summed coordinate form. -/
@[simp]
theorem pi_form : (pi L).form = LinearMap.BilinForm.pi fun i ↦ (L i).form :=
  (rfl)

/-- A family lies in the orthogonal sum exactly when each of its values lies in its summand. -/
theorem mem_pi_carrier_iff (x : ∀ i, V i) : x ∈ (pi L).carrier ↔ ∀ i, x i ∈ (L i).carrier := by
  simp

/-- A family supported at one index, with value in that summand, lies in the orthogonal sum. -/
theorem single_mem_pi_carrier [DecidableEq ι] (i : ι) {v : V i} (hv : v ∈ (L i).carrier) :
    Pi.single i v ∈ (pi L).carrier :=
  Submodule.le_comap_single_pi (fun i ↦ (L i).carrier) hv

/-- The norm on an orthogonal sum is the sum of the coordinate norms. -/
@[simp]
theorem norm_pi_apply (x : ∀ i, V i) : (pi L).norm x = ∑ i, (L i).norm (x i) := by
  simp [norm_apply]

/-- A vector supported in one summand has the norm it has in that summand. -/
-- Use explicitly: the simplifier first expands norms by `norm_pi_apply`.
theorem norm_pi_single [DecidableEq ι] (i : ι) (x : V i) :
    (pi L).norm (Pi.single i x) = (L i).norm x := by
  simp only [norm_apply, pi_form, LinearMap.BilinForm.pi_apply_single_left, Pi.single_eq_same]

/-! ## Nondegeneracy -/

/-- The orthogonal-sum form is nondegenerate exactly when every summand form is. -/
theorem nondegenerate_pi_iff :
    (pi L).form.Nondegenerate ↔ ∀ i, (L i).form.Nondegenerate := by
  rw [pi_form, LinearMap.BilinForm.nondegenerate_pi_iff]

/-- An orthogonal sum of nondegenerate integral lattices is nondegenerate. -/
instance instIsNondegeneratePi [∀ i, (L i).IsNondegenerate] : (pi L).IsNondegenerate :=
  ⟨(nondegenerate_pi_iff L).mpr fun i ↦ (L i).form_nondegenerate⟩

/-! ## Evenness and positive-definiteness -/

/-- An orthogonal sum is even exactly when every summand is even. -/
@[simp]
theorem isEven_pi_iff : (pi L).IsEven ↔ ∀ i, (L i).IsEven := by
  classical
  simp only [isEven_iff_forall_norm]
  constructor
  · intro h i v
    obtain ⟨z, hz⟩ := h ⟨_, single_mem_pi_carrier L i v.property⟩
    refine ⟨z, ?_⟩
    rw [← hz, norm_pi_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [Pi.single_eq_of_ne hji]) (by simp)]
    simp
  · intro h x
    choose z hz using fun i ↦ h i ⟨(x : ∀ i, V i) i, (mem_pi_carrier_iff L _).mp x.property i⟩
    refine ⟨∑ i, z i, ?_⟩
    rw [norm_pi_apply]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hz i

/-- An orthogonal sum of even lattices is even. -/
theorem isEven_pi {L : ∀ i, IntegralLattice (V i)} (hL : ∀ i, (L i).IsEven) : (pi L).IsEven :=
  (isEven_pi_iff L).mpr hL

/-- An orthogonal sum is positive definite exactly when every summand is. -/
@[simp]
theorem isPosDef_pi_iff : (pi L).IsPosDef ↔ ∀ i, (L i).IsPosDef := by
  rw [IsPosDef, pi_form, LinearMap.BilinForm.toQuadraticMap_pi, QuadraticMap.posDef_pi_iff]

/-! ## Rank -/

/-- The rank of an orthogonal sum is the sum of the ranks of its summands. -/
@[simp]
theorem finrank_pi : Module.finrank ℤ (pi L) = ∑ i, Module.finrank ℤ (L i) := by
  have (i : ι) := (L i).finiteDimensional
  simp only [finrank_carrier, Module.finrank_pi_fintype]

/-! ## Carrier inclusions and projections -/

/-- The canonical projection from the carrier of an orthogonal sum onto the carrier of the summand
`L i`, reading coordinate `i`. -/
def piProj (i : ι) : pi L →ₗ[ℤ] L i :=
  (LinearMap.proj i).restrict fun _ hp ↦ (mem_pi_carrier_iff L _).mp hp i

/-- The projection onto a summand reads the corresponding coordinate. -/
@[simp]
theorem coe_piProj_apply (i : ι) (p : pi L) : (piProj L i p : V i) = (p : ∀ i, V i) i :=
  (rfl)

section Single

variable [DecidableEq ι]

/-- The canonical inclusion of the carrier of the summand `L i` into the carrier of an orthogonal
sum, `a ↦ Pi.single i a`. -/
def piSingle (i : ι) : L i →ₗ[ℤ] pi L :=
  (LinearMap.single ℤ V i).restrict fun _ hv ↦ single_mem_pi_carrier L i hv

/-- The inclusion of a summand places the vector in its coordinate. -/
@[simp]
theorem coe_piSingle_apply (i : ι) (a : L i) :
    (piSingle L i a : ∀ i, V i) = Pi.single i (a : V i) :=
  (rfl)

/-- Projecting the inclusion of a summand onto the same summand is the identity. -/
@[simp]
theorem piProj_piSingle (i : ι) (a : L i) : piProj L i (piSingle L i a) = a :=
  Subtype.ext (Pi.single_eq_same i (a : V i))

/-- Projecting the inclusion of a summand onto another summand gives zero. -/
@[simp]
theorem piProj_piSingle_of_ne {i j : ι} (h : j ≠ i) (a : L i) : piProj L j (piSingle L i a) = 0 :=
  Subtype.ext (Pi.single_eq_of_ne h (a : V i))

/-- The inclusion of a summand into an orthogonal sum is injective. -/
theorem piSingle_injective (i : ι) : Function.Injective (piSingle L i) :=
  fun a b h ↦ by simpa only [piProj_piSingle] using congrArg (piProj L i) h

/-- A vector of an orthogonal sum is the sum of the inclusions of its coordinates. -/
theorem sum_piSingle_piProj (p : pi L) : ∑ i, piSingle L i (piProj L i p) = p := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, coe_piSingle_apply, coe_piProj_apply]
  exact Finset.univ_sum_single (p : ∀ i, V i)

/-- Pairing the inclusion of a summand with a vector of the orthogonal sum reads off the integral
form of that summand. -/
@[simp]
theorem integralForm_piSingle_left (i : ι) (a : L i) (p : pi L) :
    (pi L).integralForm (piSingle L i a) p = (L i).integralForm a (piProj L i p) := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, integralForm_cast, pi_form, coe_piSingle_apply,
    LinearMap.BilinForm.pi_apply_single_left, coe_piProj_apply]

end Single

/-! ## Isometries

An orthogonal sum is functorial in its summands, and invariant under reindexing the family by an
equivalence of index types.  Reindexing is how a permutation of the components of a reducible root
system acts on the orthogonal sum of their root lattices. -/

namespace Isometry

variable {L}
variable {W : ι → Type w} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
  {M : ∀ i, IntegralLattice (W i)}

/-- The orthogonal sum of a family of integral-lattice isometries, acting coordinatewise. -/
def pi (f : ∀ i, Isometry (L i) (M i)) :
    Isometry (IntegralLattice.pi L) (IntegralLattice.pi M) where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.piCongrRight fun i ↦ (f i : V i ≃ₗ[ℚ] W i)
      map_app' x y := by
        simp only [pi_form, LinearMap.BilinForm.pi_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (f i).map_app (x i) (y i) }
  map_carrier := by
    ext y
    rw [Submodule.mem_map_equiv, mem_pi_carrier_iff, mem_pi_carrier_iff]
    exact forall_congr' fun i ↦ by
      rw [← (f i).symm.apply_mem_carrier_iff, coe_symm]
      simp only [LinearEquiv.restrictScalars_symm_apply, LinearEquiv.piCongrRight_symm,
        LinearEquiv.piCongrRight_apply]

/-- The orthogonal sum of a family of isometries acts coordinatewise. -/
@[simp]
theorem pi_apply (f : ∀ i, Isometry (L i) (M i)) (x : ∀ i, V i) (i : ι) :
    pi f x i = f i (x i) :=
  (rfl)

/-- The orthogonal sum of identity isometries is the identity of the orthogonal sum. -/
@[simp]
theorem pi_refl : (pi fun i ↦ Isometry.refl (L i)) = Isometry.refl (IntegralLattice.pi L) := by
  ext x i
  simp only [pi_apply, refl_apply]

/-- The inverse of an orthogonal sum of isometries is the orthogonal sum of the inverses. -/
@[simp]
theorem pi_symm (f : ∀ i, Isometry (L i) (M i)) : (pi f).symm = pi fun i ↦ (f i).symm :=
  Isometry.ext fun y ↦ EquivLike.injective (pi f) <| by
    rw [apply_symm_apply]
    ext i
    simp only [pi_apply, apply_symm_apply]

/-- Orthogonal sums of isometries preserve composition coordinatewise. -/
@[simp]
theorem pi_trans {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℚ (X i)]
    {N : ∀ i, IntegralLattice (X i)} (f : ∀ i, Isometry (L i) (M i))
    (g : ∀ i, Isometry (M i) (N i)) :
    (pi f).trans (pi g) = pi fun i ↦ (f i).trans (g i) := by
  ext x i
  simp only [trans_apply, pi_apply]

variable (L)
variable {κ : Type x} [Fintype κ]

/-- **Reindexing an orthogonal sum.**  An equivalence `σ : κ ≃ ι` of index types induces the
isometry from the orthogonal sum of the reindexed family `k ↦ L (σ k)` to the orthogonal sum of
`L`, moving the summand in position `k` to position `σ k`. -/
def piCongrLeft (σ : κ ≃ ι) :
    Isometry (IntegralLattice.pi fun k ↦ L (σ k)) (IntegralLattice.pi L) where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.piCongrLeft ℚ V σ
      map_app' x y := by
        simp only [pi_form, LinearMap.BilinForm.pi_apply]
        rw [← σ.sum_comp]
        -- `LinearEquiv.piCongrLeft` is `Equiv.piCongrLeft` with its linear structure, and Mathlib
        -- states its evaluation only for the underlying equivalence.
        exact Finset.sum_congr rfl fun k _ ↦ congrArg₂ (fun a b ↦ (L (σ k)).form a b)
          (Equiv.piCongrLeft_apply_apply V σ x k) (Equiv.piCongrLeft_apply_apply V σ y k) }
  map_carrier := by
    ext y
    rw [Submodule.mem_map_equiv, mem_pi_carrier_iff, mem_pi_carrier_iff]
    -- The inverse of `Equiv.piCongrLeft` reads a family at `σ k`.
    exact σ.forall_congr_right (q := fun i ↦ y i ∈ (L i).carrier)

/-- Reindexing an orthogonal sum moves the coordinate in position `k` to position `σ k`. -/
@[simp]
theorem piCongrLeft_apply_apply (σ : κ ≃ ι) (x : ∀ k, V (σ k)) (k : κ) :
    piCongrLeft L σ x (σ k) = x k :=
  Equiv.piCongrLeft_apply_apply V σ x k

/-- The inverse of reindexing an orthogonal sum reads the coordinate in position `k` from
position `σ k`. -/
@[simp]
theorem piCongrLeft_symm_apply (σ : κ ≃ ι) (y : ∀ i, V i) (k : κ) :
    (piCongrLeft L σ).symm y k = y (σ k) := by
  conv_rhs => rw [← apply_symm_apply (piCongrLeft L σ) y]
  exact (piCongrLeft_apply_apply L σ _ k).symm

/-- Reindexing an orthogonal sum along the identity equivalence is the identity. -/
@[simp]
theorem piCongrLeft_refl :
    piCongrLeft L (Equiv.refl ι) = Isometry.refl (IntegralLattice.pi L) := by
  ext x i
  exact (piCongrLeft_apply_apply L (Equiv.refl ι) x i).trans
    (congrFun (refl_apply (IntegralLattice.pi L) x) i).symm

/-- Reindexing commutes with orthogonal sums of isometries: reindexing and then applying `f i` in
each position `i` agrees with applying `f (σ k)` in each position `k` and then reindexing. -/
theorem piCongrLeft_trans_pi (σ : κ ≃ ι) (f : ∀ i, Isometry (L i) (M i)) :
    (piCongrLeft L σ).trans (pi f) = (pi fun k ↦ f (σ k)).trans (piCongrLeft M σ) := by
  ext x i
  obtain ⟨k, rfl⟩ := σ.surjective i
  simp only [trans_apply, pi_apply, piCongrLeft_apply_apply]

section PiCongr

variable {L}
variable {W' : κ → Type w} [∀ k, AddCommGroup (W' k)] [∀ k, Module ℚ (W' k)]
  {M' : ∀ k, IntegralLattice (W' k)}

/-- **Transporting an orthogonal sum along an equivalence of indices and summandwise isometries.**
Given `σ : ι ≃ κ` and isometries `f i : L i ≅ M' (σ i)`, this is the isometry
`⊥ i, L i ≅ ⊥ k, M' k` moving the summand in position `i` to `σ i` through `f i`, the lattice
counterpart of `Equiv.piCongr`. -/
def piCongr (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i))) :
    Isometry (IntegralLattice.pi L) (IntegralLattice.pi M') :=
  (pi f).trans (piCongrLeft M' σ)

/-- `Isometry.piCongr` is the orthogonal sum of `f` followed by `Isometry.piCongrLeft`. -/
theorem piCongr_def (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i))) :
    piCongr σ f = (pi f).trans (piCongrLeft M' σ) :=
  (rfl)

/-- `Isometry.piCongr` places `f i (x i)` in position `σ i`. -/
@[simp]
theorem piCongr_apply_apply (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i)))
    (x : ∀ i, V i) (i : ι) :
    piCongr σ f x (σ i) = f i (x i) := by
  rw [piCongr, trans_apply, piCongrLeft_apply_apply, pi_apply]

/-- The inverse of `Isometry.piCongr` reads position `σ i` through `(f i).symm`. -/
@[simp]
theorem piCongr_symm_apply (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i)))
    (y : ∀ k, W' k) (i : ι) :
    (piCongr σ f).symm y i = (f i).symm (y (σ i)) := by
  rw [piCongr, symm_trans, trans_apply, pi_symm, pi_apply, piCongrLeft_symm_apply]

/-- `Isometry.piCongr` moves a vector supported in position `i` to position `σ i` through `f i`. -/
@[simp]
theorem piCongr_apply_single [DecidableEq ι] [DecidableEq κ] (σ : ι ≃ κ)
    (f : ∀ i, Isometry (L i) (M' (σ i))) (i : ι) (x : V i) :
    piCongr σ f (Pi.single i x) = Pi.single (σ i) (f i x) := by
  ext k
  obtain ⟨j, rfl⟩ := σ.surjective k
  rw [piCongr_apply_apply]
  rcases eq_or_ne j i with rfl | h
  · simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, map_zero, Pi.single_eq_of_ne (σ.injective.ne h)]

/-- `Isometry.piCongr` carries the inclusion of the summand `L i` to the inclusion of the summand
`M' (σ i)` through `f i`. -/
@[simp]
theorem piCongr_carrierEquiv_piSingle [DecidableEq ι] [DecidableEq κ] (σ : ι ≃ κ)
    (f : ∀ i, Isometry (L i) (M' (σ i))) (i : ι) (a : L i) :
    (piCongr σ f).carrierEquiv (piSingle L i a) = piSingle M' (σ i) ((f i).carrierEquiv a) :=
  Subtype.ext <| by
    rw [coe_carrierEquiv_apply, coe_piSingle_apply, coe_piSingle_apply, coe_carrierEquiv_apply,
      piCongr_apply_single]

/-- The projection onto the summand `M' (σ i)` of the image under `Isometry.piCongr` is the image
under `f i` of the projection onto the summand `L i`. -/
@[simp]
theorem piProj_piCongr_carrierEquiv (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i))) (i : ι)
    (p : IntegralLattice.pi L) :
    piProj M' (σ i) ((piCongr σ f).carrierEquiv p) = (f i).carrierEquiv (piProj L i p) :=
  Subtype.ext <| by
    rw [coe_piProj_apply, coe_carrierEquiv_apply, coe_carrierEquiv_apply, coe_piProj_apply,
      piCongr_apply_apply]

/-- Along a fixed equivalence of indices, `Isometry.piCongr` is injective in the summandwise
isometries. -/
theorem piCongr_injective (σ : ι ≃ κ) :
    Function.Injective (piCongr σ : (∀ i, Isometry (L i) (M' (σ i))) → _) := by
  classical
  intro f g h
  funext i
  ext x
  simpa using congrFun (DFunLike.congr_fun h (Pi.single i x)) (σ i)

/-- When every summand space is nonzero, the equivalence of indices of `Isometry.piCongr` is
determined by the isometry: it sends `i` to the position of the image of the summand `i`. -/
theorem eq_of_piCongr_eq [∀ i, Nontrivial (V i)] {σ τ : ι ≃ κ}
    {f : ∀ i, Isometry (L i) (M' (σ i))} {g : ∀ i, Isometry (L i) (M' (τ i))}
    (h : piCongr σ f = piCongr τ g) : σ = τ := by
  classical
  ext i
  by_contra hne
  obtain ⟨x, hx⟩ := exists_ne (0 : V i)
  have hσ := congrFun (DFunLike.congr_fun h (Pi.single i x)) (σ i)
  rw [piCongr_apply_single, piCongr_apply_single, Pi.single_eq_same,
    Pi.single_eq_of_ne hne] at hσ
  exact hx ((map_eq_zero_iff (f i) (EquivLike.injective (f i))).mp hσ)

/-- `Isometry.piCongr` along the identity equivalence and identity summand isometries is the
identity. -/
@[simp]
theorem piCongr_refl :
    piCongr (Equiv.refl ι) (fun i ↦ Isometry.refl (L i)) =
      Isometry.refl (IntegralLattice.pi L) := by
  ext x i
  exact (piCongr_apply_apply (Equiv.refl ι) _ x i).trans
    ((refl_apply (L i) (x i)).trans (congrFun (refl_apply (IntegralLattice.pi L) x) i).symm)

/-- `Isometry.pi` is the specialization of `Isometry.piCongr` to the identity index
equivalence. -/
theorem pi_eq_piCongr (f : ∀ i, Isometry (L i) (M i)) :
    pi f = piCongr (Equiv.refl ι) f := by
  ext x i
  exact (pi_apply f x i).trans (piCongr_apply_apply (Equiv.refl ι) f x i).symm

/-- `Isometry.piCongrLeft` is the specialization of `Isometry.piCongr` to identity summand
isometries. -/
theorem piCongrLeft_eq_piCongr (σ : κ ≃ ι) :
    piCongrLeft L σ = piCongr σ fun k ↦ Isometry.refl (L (σ k)) := by
  rw [piCongr_def, pi_refl, refl_trans]

/-- Composing two `Isometry.piCongr` maps composes the index equivalences and summand
isometries. -/
@[simp]
theorem piCongr_trans {μ : Type*} [Fintype μ] {X : μ → Type*} [∀ m, AddCommGroup (X m)]
    [∀ m, Module ℚ (X m)] {N : ∀ m, IntegralLattice (X m)} (σ : ι ≃ κ)
    (f : ∀ i, Isometry (L i) (M' (σ i))) (τ : κ ≃ μ)
    (g : ∀ k, Isometry (M' k) (N (τ k))) :
    (piCongr σ f).trans (piCongr τ g) =
      piCongr (σ.trans τ) fun i ↦ (f i).trans (g (σ i)) := by
  ext x m
  obtain ⟨k, rfl⟩ := τ.surjective m
  obtain ⟨i, rfl⟩ := σ.surjective k
  rw [trans_apply, piCongr_apply_apply, piCongr_apply_apply]
  exact (trans_apply (f i) (g (σ i)) (x i)).symm.trans
    (piCongr_apply_apply (σ.trans τ) (fun j ↦ (f j).trans (g (σ j))) x i).symm

/-- **Transporting an orthogonal sum with summandwise isometries indexed by the target.**  Given
`σ : ι ≃ κ` and isometries `f k : L (σ.symm k) ≅ M' k`, this is the isometry
`⊥ i, L i ≅ ⊥ k, M' k` whose `k`-th coordinate is `f k (x (σ.symm k))`, the lattice counterpart of
`Equiv.piCongr'`. -/
def piCongr' (σ : ι ≃ κ) (f : ∀ k, Isometry (L (σ.symm k)) (M' k)) :
    Isometry (IntegralLattice.pi L) (IntegralLattice.pi M') :=
  (piCongr σ.symm fun k ↦ (f k).symm).symm

/-- `Isometry.piCongr'` evaluates at coordinate `k` by applying `f k` to coordinate `σ.symm k`. -/
@[simp]
theorem piCongr'_apply (σ : ι ≃ κ) (f : ∀ k, Isometry (L (σ.symm k)) (M' k))
    (x : ∀ i, V i) (k : κ) :
    piCongr' σ f x k = f k (x (σ.symm k)) := by
  rw [piCongr', piCongr_symm_apply, symm_symm]

/-- The inverse of `Isometry.piCongr'` evaluates at `σ.symm k` by applying `(f k).symm` to
coordinate `k`. -/
@[simp]
theorem piCongr'_symm_apply_symm_apply (σ : ι ≃ κ) (f : ∀ k, Isometry (L (σ.symm k)) (M' k))
    (y : ∀ k, W' k) (k : κ) :
    (piCongr' σ f).symm y (σ.symm k) = (f k).symm (y k) := by
  rw [piCongr', symm_symm, piCongr_apply_apply]

/-- The inverse of `Isometry.piCongr` is `Isometry.piCongr'` along `σ.symm` with inverted summand
isometries. -/
theorem piCongr_symm (σ : ι ≃ κ) (f : ∀ i, Isometry (L i) (M' (σ i))) :
    (piCongr σ f).symm = piCongr' σ.symm fun i ↦ (f i).symm := by
  ext y i
  exact (piCongr_symm_apply σ f y i).trans
    (piCongr'_apply σ.symm (fun j ↦ (f j).symm) y i).symm

/-- The inverse of `Isometry.piCongr'` is `Isometry.piCongr` along `σ.symm` with inverted summand
isometries. -/
theorem piCongr'_symm (σ : ι ≃ κ) (f : ∀ k, Isometry (L (σ.symm k)) (M' k)) :
    (piCongr' σ f).symm = piCongr σ.symm fun k ↦ (f k).symm :=
  symm_symm _

/-- `Isometry.piCongr'` along the identity equivalence and identity summand isometries is the
identity. -/
@[simp]
theorem piCongr'_refl :
    piCongr' (Equiv.refl ι) (fun i ↦ Isometry.refl (L i)) =
      Isometry.refl (IntegralLattice.pi L) := by
  ext x i
  exact (piCongr'_apply (Equiv.refl ι) _ x i).trans
    ((refl_apply (L i) (x i)).trans (congrFun (refl_apply (IntegralLattice.pi L) x) i).symm)

/-- Composing two `Isometry.piCongr'` maps composes the index equivalences and the pulled-back
summand isometries. -/
@[simp]
theorem piCongr'_trans {μ : Type*} [Fintype μ] {X : μ → Type*} [∀ m, AddCommGroup (X m)]
    [∀ m, Module ℚ (X m)] {N : ∀ m, IntegralLattice (X m)} (σ : ι ≃ κ)
    (f : ∀ k, Isometry (L (σ.symm k)) (M' k)) (τ : κ ≃ μ)
    (g : ∀ m, Isometry (M' (τ.symm m)) (N m)) :
    (piCongr' σ f).trans (piCongr' τ g) =
      piCongr' (σ.trans τ) fun m ↦ (f (τ.symm m)).trans (g m) := by
  unfold piCongr'
  rw [← symm_trans, piCongr_trans]
  have hfn :
      (fun m ↦ (g m).symm.trans (f (τ.symm m)).symm) =
        (fun m ↦ ((f (τ.symm m)).trans (g m)).symm) :=
    funext fun m ↦ (symm_trans _ _).symm
  exact congrArg Isometry.symm (congrArg (piCongr (σ.trans τ).symm) hfn)

end PiCongr

section Unique

variable [Unique ι]

/-- Evaluation is an isometry from a one-summand orthogonal sum to its sole summand. -/
def piUnique : Isometry (IntegralLattice.pi L) (L default) where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.piUnique ℚ V
      map_app' x y := by simp [pi_form, LinearMap.BilinForm.pi_apply] }
  map_carrier := by
    ext y
    rw [Submodule.mem_map_equiv, mem_pi_carrier_iff]
    constructor
    · intro h
      exact h default
    · intro h i
      obtain rfl := Unique.eq_default i
      exact h

/-- The one-summand isometry evaluates at the unique index. -/
@[simp]
theorem piUnique_apply (x : ∀ i, V i) : piUnique L x = x default := (rfl)

/-- The inverse one-summand isometry places a vector in the unique coordinate. -/
@[simp]
theorem piUnique_symm_apply (y : V default) :
    (piUnique L).symm y = uniqueElim y := by
  refine EquivLike.injective (piUnique L) ?_
  simp

end Unique

end Isometry

end TauCeti.IntegralLattice
