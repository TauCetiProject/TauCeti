/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.BoundedChain
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RankTwo.DyckChain
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The zero fibre of the minuscule convolution map in rank two

Let `k` be a commutative ring and `p` a prime. A point of the `2 n`-step minuscule convolution
Grassmannian of `GL₂` over a perfect `k`-algebra `S` of characteristic `p` is a chain of lattices
`Λ₀, Λ₁, …, Λ_{2n}` in `W(S)[1/p]²`, beginning with the standard lattice, such that `Λ_i` and
`Λ_{i+1}` are in relative position `(1, 0)` at every perfect field point. The convolution map sends
it to `Λ_{2n}`. Its *zero fibre* is the locus `Λ_{2n} = p ^ n Λ₀`, which is the fibre over the base
point of the affine Grassmannian of `PGL₂`.

For `h : ℕ → ℕ`, we define the locus of Dyck chains of shape `h`, by the equations
`Λ_j = p ^ ((j - i)/2) Λ_i` for the level chords `(i, j)` of `h`. We show that the zero fibre is the
union, on points over perfect fields, of these loci for the height functions of the Dyck words of
semilength `n`. Each of them is closed, and if `p` is not a unit in `k` they are not contained in
each other. So then there are `catalan n` of them: one for `n = 0` and `n = 1`, and two for
`n = 2`. Neither the loci nor their number depends on a ring of coefficients for sheaves.

## Main definitions

* `TauCeti.AffineGrassmannian.wittMinusculeChains`: the chains of minuscule steps which begin with
  the standard lattice.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber`: the zero fibre.
* `TauCeti.AffineGrassmannian.wittDyckChains`: the locus of Dyck chains of a given shape.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittDyckChains`: the equations of the locus of Dyck chains.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber_obj_eq_iUnion`: the decomposition of the zero
  fibre.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittDyckChains_iff` and
  `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittMinusculeZeroFiber_iff`: the loci are closed
  in the product of affine Grassmannians.
* `TauCeti.AffineGrassmannian.wittDyckChains_height_le_iff`: the loci of different Dyck words are
  not contained in each other.
* `TauCeti.AffineGrassmannian.card_range_wittDyckChains_height`: their number is `catalan n`.

## References

* M. Fontaine, J. Kamnitzer and G. Kuperberg, *Buildings, spiders, and geometric Satake*,
  Compos. Math. 149 (2013), for the fibres of convolution maps in equal characteristic.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), for convolution in the Witt vector affine Grassmannian.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ} {h : ℕ → ℕ} {d : ℕ}
  {S : PerfectFpAlgCat.{w} p k}

local notation "𝕎" => WittVector p

/-- The lattices of rank two over `W(A)`. -/
local notation "Lat(" A ")" => ProjectiveLattice (WittVector p A)
  (Localization.Away (p : WittVector p A)) (Fin 2 → Localization.Away (p : WittVector p A))

/-! ### The loci -/

variable (p k d) in
/-- **The chains of `d` minuscule steps** in the Witt vector affine Grassmannian of `GL₂`: the
chains `Λ₀, …, Λ_d` of lattices such that `Λ₀` is the standard lattice, and `Λ_i` and `Λ_{i+1}` are
in relative position `(1, 0)` at every perfect field point. They are the points of the `d`-step
minuscule convolution Grassmannian. The position `(1, 0)` is minimal, so that it is enough to bound
the steps by it. -/
noncomputable def wittMinusculeChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  { obj S := {Λ | Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2)}
    map {S T} f Λ hΛ := by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, FunctorToTypes.pi_map_apply, hΛ,
        perfectAlgebraWittLatticeFunctor_map_apply]
      exact awayNatCastBaseChange_standard _ } ⊓
    wittBoundedChains k fun _ : Fin d ↦ Pi.single 0 1

variable (p k h d) in
/-- **The Dyck chains of shape `h`** in the Witt vector affine Grassmannian of `GL₂`: the chains
`Λ₀, …, Λ_d` of minuscule steps, beginning with the standard lattice, such that `Λ_i` and `Λ_j` are
in relative position `(m, m)`, for `m = (j - i)/2`, whenever `(i, j)` is a level chord of `h`. By
`TauCeti.AffineGrassmannian.mem_wittDyckChains` the last condition is the equation
`Λ_j = p ^ ((j - i)/2) Λ_i`, and by
`TauCeti.AffineGrassmannian.mem_wittDyckChains_iff_forall_perfectField` the chains are those which
are Dyck chains of shape `h` (`TauCeti.ProjectiveLattice.IsDyckChain`) at every perfect field
point. -/
noncomputable def wittDyckChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittMinusculeChains p k d ⊓ wittRelativePositionLELocus
    (fun (x : {x : Fin (d + 1) × Fin (d + 1) // IsLevelChord h x.1 x.2}) _ ↦
      (((x.val.2 - x.val.1 : ℕ) / 2 : ℕ) : ℤ))
    (fun x ↦ FunctorToTypes.pi.π _ x.val.1) fun x ↦ FunctorToTypes.pi.π _ x.val.2

variable (p k n) in
/-- **The zero fibre of the minuscule convolution map** of `2 n` steps, for the Witt vector affine
Grassmannian of `GL₂`: the chains `Λ₀, …, Λ_{2n}` of minuscule steps, beginning with the standard
lattice, such that `Λ₀` and `Λ_{2n}` are in relative position `(n, n)`. By
`TauCeti.AffineGrassmannian.mem_wittMinusculeZeroFiber` the last condition is the equation
`Λ_{2n} = p ^ n Λ₀`. In the affine Grassmannian of `PGL₂`, it says that `Λ_{2n}` is the base
point. -/
noncomputable def wittMinusculeZeroFiber : Subfunctor (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittMinusculeChains p k (2 * n) ⊓ wittRelativePositionLELocus (fun (_ : Unit) _ ↦ (n : ℤ))
    (fun _ ↦ FunctorToTypes.pi.π _ 0) fun _ ↦ FunctorToTypes.pi.π _ (Fin.last _)

variable {Λ : Fin (d + 1) → ProjectiveLattice (WittVector p S.obj)
  (Localization.Away (p : WittVector p S.obj)) (Fin 2 → Localization.Away (p : WittVector p S.obj))}

/-- The chains of minuscule steps are those with steps of type `(1, 0)` which begin with the
standard lattice. -/
@[simp↓]
theorem mem_wittMinusculeChains : Λ ∈ (wittMinusculeChains p k d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      ∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ) :=
  -- By definition, membership in the intersection of two subfunctors is the conjunction.
  and_congr_right fun _ ↦ mem_wittBoundedChains.trans <| forall_congr' fun _ ↦
    hasWittRelativePositionLE_iff_of_forall_eq_or_eq (m := 0) (by simp [Fin.forall_fin_two])

/-- **Equations for the Dyck chains.** A chain `Λ₀, …, Λ_d` over a perfect algebra is a Dyck chain
of shape `h` exactly when `Λ₀` is the standard lattice, `Λ_i` and `Λ_{i+1}` are in relative position
`(1, 0)`, and `Λ_j = p ^ ((j - i)/2) Λ_i` for all level chords `(i, j)` of `h`. -/
@[simp↓]
theorem mem_wittDyckChains : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      (∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
      ∀ i j : Fin (d + 1), IsLevelChord h i j → Λ j =
        GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^
            (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i := by
  have := S.property.perfectRing
  refine (and_congr mem_wittMinusculeChains (mem_wittRelativePositionLELocus.trans ?_)).trans
    and_assoc
  rw [Subtype.forall, Prod.forall]
  exact forall₃_congr fun _ _ _ ↦
    hasWittRelativePositionLE_const_iff S.property.natCast_eq_zero _

/-- The chains in `TauCeti.AffineGrassmannian.wittDyckChains` are those which begin with the
standard lattice and are Dyck chains of shape `h` at every perfect field point. -/
theorem mem_wittDyckChains_iff_forall_perfectField : Λ ∈ (wittDyckChains p k h d).obj S ↔
    Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ) := by
  have := S.property.perfectRing
  refine mem_wittDyckChains.trans (and_congr_right fun _ ↦
    ⟨fun H K _ _ _ φ ↦ ⟨fun i ↦ hasWittRelativePosition_iff.1 (H.1 i) φ, fun i j hij ↦ ?_⟩,
      fun H ↦ ⟨fun i ↦ hasWittRelativePosition_iff.2 fun K _ _ _ φ ↦ (H φ).step i,
        fun i j hij ↦ ?_⟩⟩)
  · rw [H.2 i j hij]
    exact awayNatCastBaseChange_scalar_smul _ _ _ _ _
  · refine (hasWittRelativePosition_const_iff S.property.natCast_eq_zero _).1
      (hasWittRelativePosition_iff.2 fun K _ _ _ φ ↦ ?_)
    exact hasWittRelativePosition_iff_hasRelativePosition.1
      ((hasWittRelativePosition_const_iff (CharP.cast_eq_zero K p) _).2 ((H φ).eq_smul i j hij))

/-- Over a perfect field, the points are the Dyck chains which begin with the standard lattice. -/
theorem mem_wittDyckChains_field_iff {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : Fin (d + 1) → Lat(K)} :
    Λ ∈ (wittDyckChains p k h d).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      Λ 0 = standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2) ∧
        IsDyckChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) h Λ := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  exact mem_wittDyckChains.trans (and_congr_right fun _ ↦
    ⟨fun H ↦ ⟨fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.1 (H.1 i), H.2⟩,
      fun H ↦ ⟨fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.2 (H.step i), H.eq_smul⟩⟩)

/-- The zero fibre consists of the chains with steps of type `(1, 0)` from the standard lattice
`Λ₀` to `p ^ n Λ₀`. -/
@[simp↓]
theorem mem_wittMinusculeZeroFiber {Λ : Fin (2 * n + 1) → Lat(S.obj)} :
    Λ ∈ (wittMinusculeZeroFiber p k n).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        (∀ i : Fin (2 * n), HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
        Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^ (n : ℤ)) • Λ 0 := by
  have := S.property.perfectRing
  exact (and_congr mem_wittMinusculeChains (mem_wittRelativePositionLELocus.trans
    ((forall_const Unit).trans
      (hasWittRelativePositionLE_const_iff S.property.natCast_eq_zero _)))).trans and_assoc

/-- The Dyck chains of every shape are chains of minuscule steps. -/
theorem wittDyckChains_le_wittMinusculeChains :
    wittDyckChains.{w} p k h d ≤ wittMinusculeChains p k d :=
  inf_le_left

/-- The zero fibre consists of chains of minuscule steps. -/
theorem wittMinusculeZeroFiber_le_wittMinusculeChains :
    wittMinusculeZeroFiber.{w} p k n ≤ wittMinusculeChains p k (2 * n) :=
  inf_le_left

/-- The Dyck chains for the height function of a Dyck word of semilength `n` are contained in the
zero fibre. -/
theorem wittDyckChains_height_le {q : DyckWord} (hq : q.semilength = n) :
    wittDyckChains.{w} p k q.height (2 * n) ≤ wittMinusculeZeroFiber p k n := by
  intro S Λ hΛ
  obtain ⟨h0, hstep, hchord⟩ := mem_wittDyckChains.1 hΛ
  have hq' := hq ▸ q.isDyckHeight_height
  refine mem_wittMinusculeZeroFiber.2 ⟨h0, hstep, (hchord 0 (Fin.last _) ⟨Nat.zero_le _, ?_,
    fun l _ ↦ hq'.zero.trans_le (Nat.zero_le _)⟩).trans (by simp)⟩
  exact hq'.zero.trans (q.height_eq_zero (by simp [hq])).symm

/-- **Decomposition of the zero fibre.** Over a perfect field, the points of the zero fibre of the
minuscule convolution map of `2 n` steps are the union of the Dyck chains for the Dyck words of
semilength `n`. -/
theorem wittMinusculeZeroFiber_obj_eq_iUnion (hS : IsField S.obj) :
    (wittMinusculeZeroFiber p k n).obj S =
      ⋃ q : {q : DyckWord // q.semilength = n},
        (wittDyckChains p k q.val.height (2 * n)).obj S := by
  refine Set.Subset.antisymm (fun Λ hΛ ↦ ?_)
    (Set.iUnion_subset fun q ↦ wittDyckChains_height_le q.property S)
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  obtain ⟨h0, hstep, hl⟩ := mem_wittMinusculeZeroFiber.1 hΛ
  obtain ⟨q, hq, hΛ⟩ := exists_dyckWord_isDyckChain (WittVector.irreducible p)
    (fun i ↦ hasWittRelativePosition_iff_hasRelativePosition.1 (hstep i)) hl
  exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, mem_wittDyckChains_field_iff.2 ⟨h0, hΛ⟩⟩

/-! ### Closedness -/

/-- **The chains of minuscule steps are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeChains_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈
          (wittMinusculeChains p k d).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff
    (exists_ideal_perfectAlgebraWittLatticeFunctor_map_eq_standard_iff (Λ 0))
    (exists_ideal_map_mem_wittBoundedChains_iff _ Λ)

/-- **The Dyck chains of shape `h` are closed** in the product of affine Grassmannians. -/
theorem exists_ideal_map_mem_wittDyckChains_iff (h : ℕ → ℕ)
    (Λ : (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (d + 1) ↦ perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈
          (wittDyckChains p k h d).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff (exists_ideal_map_mem_wittMinusculeChains_iff Λ)
    (exists_ideal_map_mem_wittRelativePositionLELocus_iff _ _ _ Λ)

/-- **The zero fibre of the minuscule convolution map is closed** in the product of affine
Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeZeroFiber_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
          perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈ (wittMinusculeZeroFiber p k n).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff (exists_ideal_map_mem_wittMinusculeChains_iff Λ)
    (exists_ideal_map_mem_wittRelativePositionLELocus_iff _ _ _ Λ)

/-! ### The loci of different Dyck words -/

/-- **The loci of different Dyck words are not contained in each other**, if `p` is not a unit in
`k`. If it is one, the loci have no points over nonzero rings. -/
theorem wittDyckChains_height_le_iff (hp : ¬ IsUnit (p : k)) {q q' : DyckWord}
    (hq : q.semilength = n) (hq' : q'.semilength = n) : wittDyckChains.{u} p k q.height (2 * n) ≤
      wittDyckChains p k q'.height (2 * n) ↔ q = q' := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  -- Take a free chain over an algebraic closure `K` of a residue field of characteristic `p`.
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (k ⧸ m)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap (k ⧸ m) K), ← map_natCast (Ideal.Quotient.mk m),
      Ideal.Quotient.eq_zero_iff_mem.2 hpm, map_zero])
  have hK : CommAlgCat.isPerfectFpAlgebra p (.of k K) :=
    CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero K p⟩
  have : Infinite (𝕎 K ⧸ Ideal.span {(p : 𝕎 K)}) := .of_injective _
    (WittVector.quotientPEquivOfNatCastEqZero (CharP.cast_eq_zero K p)).symm.injective
  have hqh := hq ▸ q.isDyckHeight_height
  have hqh' := hq' ▸ q'.isDyckHeight_height
  obtain ⟨Λ, h0, hΛ, hfree⟩ := exists_isDyckChain_forall_isLevelChord
    (hξ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K))
    (fun Λ ↦ by
      obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
      exact infinite_setOf_hasRelativePosition_single g) hqh
    (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2))
  have hΛ' := (mem_wittDyckChains_field_iff.1
    (hle ⟨.of k K, hK⟩ (mem_wittDyckChains_field_iff.2 ⟨h0, hΛ⟩))).2
  -- Its equations are those for the chords of `q`, so the chords of `q'` are chords of `q`.
  refine DyckWord.eq_of_isLevelChord_imp hq hq' fun i j hj hij ↦ ?_
  let i' : Fin (2 * n + 1) := ⟨i, Nat.lt_succ_of_le (hij.le.trans hj)⟩
  let j' : Fin (2 * n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact hfree i' j' hij.le (hqh'.even_sub hij hj) (hΛ'.eq_smul i' j' hij)

variable (n) in
/-- If `p` is not a unit in `k`, there are `catalan n` different loci of Dyck chains for the Dyck
words of semilength `n`. By `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber_obj_eq_iUnion` their
union is the zero fibre on points over perfect fields. -/
theorem card_range_wittDyckChains_height (hp : ¬ IsUnit (p : k)) :
    Nat.card (Set.range fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n)) = catalan n := by
  have hinj : Function.Injective fun q : {q : DyckWord // q.semilength = n} ↦
      wittDyckChains.{u} p k q.val.height (2 * n) := fun q q' h ↦
    Subtype.ext ((wittDyckChains_height_le_iff hp q.property q'.property).1 h.le)
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end TauCeti.AffineGrassmannian
