/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
public import TauCeti.ModelTheory.OMinimal.RealExpansion
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence
import TauCeti.ModelTheory.OMinimal.Cell.Fiber
import TauCeti.ModelTheory.OMinimal.CurveSelection
import TauCeti.Topology.Connected.OverlapChain
import TauCeti.Topology.ConnectedComponents

/-!
# Connected components, definable paths, and fibre bounds

Let `S` be an o-minimal structure on a conditionally complete densely ordered linear order `R`
without endpoints, equipped with the order topology. Then every cell of `S` is connected
(`TauCeti.OMinimalStructure.IsCell.isConnected`). Consequently every definable set `A ⊆ Rⁿ` has
finitely many connected components, each definable and a union of the cells it contains from any
cell decomposition partitioning `A`
(`TauCeti.OMinimalStructure.IsCellDecomposition.connectedComponentIn_eq_sUnion`,
`TauCeti.OMinimalStructure.Definable.connectedComponentIn`,
`TauCeti.OMinimalStructure.Definable.finite_image_connectedComponentIn`,
`TauCeti.OMinimalStructure.Definable.finite_connectedComponents`).

Applying a cell decomposition after permuting coordinates gives a uniform bound on the number of
connected components of the fibres of a definable family `A ⊆ Rᵐ⁺ⁿ`
(`TauCeti.OMinimalStructure.Definable.exists_ncard_image_connectedComponentIn_fiber_le`,
`TauCeti.OMinimalStructure.Definable.exists_natCard_connectedComponents_fiber_le`).

When `R` is an ordered field in which addition and multiplication are definable, every cell is
definably path connected (`TauCeti.OMinimalStructure.IsCell.exists_definableMapOn_Icc`), and by
combining this with curve selection every connected definable set is definably path connected
(`TauCeti.OMinimalStructure.Definable.exists_definableMapOn_Icc_of_isPreconnected`).

Over `ℝ`, the corresponding results are also exported directly in the namespace
`TauCeti.IsOMinimalExpansion` for any first-order o-minimal expansion of the real field.

## References

* L. van den Dries and C. Miller, *Geometric categories and o-minimal structures*, Duke Math. J. 84
  (1996), 497–540, §§4.3, 4.4, 4.6.
* L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
  Note Series 248, Cambridge University Press, 1998, Chapter 3 and Chapter 6.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

/-! ### Connectedness of cells and connected components -/

section Connected

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [TopologicalSpace R] [OrderTopology R]
  {S : OMinimalStructure R} {m n d : ℕ}

/-- For a band cell `C` over `D`, the image under `Fin.tail` of `C ∩ W` for an open set `W` is the
trace on `D` of an open set in the base space. -/
private theorem exists_isOpen_inter_eq_image_tail {D : Set (Fin n → R)}
    {l u : Option ((Fin n → R) → R)}
    (hcell : S.IsCell (n + 1) (d + 1)
      {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧ ∀ g ∈ u, x 0 < g (Fin.tail x)})
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) {W : Set (Fin (n + 1) → R)} (hWo : IsOpen W) :
    ∃ W' : Set (Fin n → R), IsOpen W' ∧
      D ∩ W' = Fin.tail '' ({x : Fin (n + 1) → R | Fin.tail x ∈ D ∧
        (∀ f ∈ l, f (Fin.tail x) < x 0) ∧ ∀ g ∈ u, x 0 < g (Fin.tail x)} ∩ W) := by
  let C : Set (Fin (n + 1) → R) := {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
    ∀ g ∈ u, x 0 < g (Fin.tail x)}
  have htailC : Fin.tail '' C = D := image_tail_band D hlu
  have hsub : IsOpen (Subtype.val ⁻¹' (Fin.tail '' (C ∩ W)) : Set D) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨_, _⟩ ⟨z, ⟨hzC, hzW⟩, rfl⟩
    rw [preimage_coe_mem_nhds_subtype]
    dsimp only
    rw [← htailC, ← hcell.map_tail_nhdsWithin hzC]
    exact image_mem_map (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hWo.mem_nhds hzW)))
  obtain ⟨W', hW'o, hW'⟩ := isOpen_induced_iff.1 hsub
  refine ⟨W', hW'o, ?_⟩
  ext y
  refine ⟨fun ⟨hyD, hyW'⟩ => ?_, fun ⟨z, hz, hy⟩ => ?_⟩
  · have : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' W' := hyW'
    rwa [hW'] at this
  · subst hy
    have : (⟨Fin.tail z, hz.1.1⟩ : D) ∈ Subtype.val ⁻¹' (Fin.tail '' (C ∩ W)) := ⟨z, hz, rfl⟩
    rw [← hW'] at this
    exact ⟨hz.1.1, this⟩

/-- Every cell of an o-minimal structure on a conditionally complete densely ordered linear order
without endpoints is connected. -/
theorem IsCell.isConnected {C : Set (Fin n → R)} (h : S.IsCell n d C) : IsConnected C := by
  induction h with
  | zero => exact isConnected_univ
  | @graph n _ D f _ _ hfc ih =>
    have heq : {x : Fin (n + 1) → R | Fin.tail x ∈ D ∧ x 0 = f (Fin.tail x)} =
        (fun y => Fin.cons (f y) y) '' D := by
      ext x
      refine ⟨fun ⟨hxD, hx0⟩ => ⟨Fin.tail x, hxD, by dsimp only; rw [← hx0, Fin.cons_self_tail]⟩,
        ?_⟩
      rintro ⟨y, hyD, rfl⟩
      exact ⟨by simpa using hyD, by simp⟩
    rw [heq]
    exact ih.image _ (hfc.finCons (π := fun _ => R) continuousOn_id)
  | @band n d D l u hD _ _ hlu ih =>
    let C : Set (Fin (n + 1) → R) := {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
      ∀ g ∈ u, x 0 < g (Fin.tail x)}
    have hcell : S.IsCell (n + 1) (d + 1) C := IsCell.band l u hD ‹_› ‹_› hlu
    have htailC : Fin.tail '' C = D := image_tail_band D hlu
    refine ⟨hcell.nonempty, fun U V hUo hVo hcov hU hV => ?_⟩
    by_contra hdisj
    obtain ⟨U', hU'o, hU'eq⟩ := exists_isOpen_inter_eq_image_tail hcell hlu hUo
    obtain ⟨V', hV'o, hV'eq⟩ := exists_isOpen_inter_eq_image_tail hcell hlu hVo
    have hDcov : D ⊆ U' ∪ V' := by
      intro y hyD
      obtain ⟨z, hzC, rfl⟩ : y ∈ Fin.tail '' C := htailC.symm ▸ hyD
      exact (hcov hzC).imp
        (fun hzU => ((Set.ext_iff.1 hU'eq (Fin.tail z)).2 ⟨z, ⟨hzC, hzU⟩, rfl⟩).2)
        (fun hzV => ((Set.ext_iff.1 hV'eq (Fin.tail z)).2 ⟨z, ⟨hzC, hzV⟩, rfl⟩).2)
    obtain ⟨y, hyD, hyU', hyV'⟩ := ih.isPreconnected U' V' hU'o hV'o hDcov
      (by rw [hU'eq]; exact hU.image Fin.tail) (by rw [hV'eq]; exact hV.image Fin.tail)
    obtain ⟨z, ⟨hzC, hzU⟩, hzy⟩ := (Set.ext_iff.1 hU'eq y).1 ⟨hyD, hyU'⟩
    obtain ⟨w, ⟨hwC, hwV⟩, hwy⟩ := (Set.ext_iff.1 hV'eq y).1 ⟨hyD, hyV'⟩
    let ins : R → Fin (n + 1) → R := fun t => Fin.cons (α := fun _ => R) t y
    have hc1 : Continuous ins := by fun_prop
    have hz' : ins (z 0) = z := by dsimp only [ins]; rw [← hzy, Fin.cons_self_tail]
    have hw' : ins (w 0) = w := by dsimp only [ins]; rw [← hwy, Fin.cons_self_tail]
    obtain ⟨t, htC, htU, htV⟩ := (hcell.ordConnected_setOf_cons_mem y).isPreconnected
      (ins ⁻¹' U) (ins ⁻¹' V) (hUo.preimage hc1) (hVo.preimage hc1) (fun _ ht => hcov ht)
      ⟨z 0, hz'.symm ▸ hzC, hz'.symm ▸ hzU⟩
      ⟨w 0, hw'.symm ▸ hwC, hw'.symm ▸ hwV⟩
    exact hdisj ⟨ins t, htC, htU, htV⟩

/-- In a cell decomposition partitioning a set `A`, every connected component of `A` is the union
of the cells it contains. -/
theorem IsCellDecomposition.connectedComponentIn_eq_sUnion {𝒟 : Set (Set (Fin n → R))}
    (h𝒟 : S.IsCellDecomposition n 𝒟) {A : Set (Fin n → R)}
    (hA : ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A) (x : Fin n → R) :
    connectedComponentIn A x = ⋃₀ {C ∈ 𝒟 | C ⊆ connectedComponentIn A x} := by
  have hcover : ⋃₀ {C ∈ 𝒟 | C ⊆ A} = A ∩ univ := by
    rw [inter_univ]
    exact h𝒟.sUnion_sep_subset hA
  have h := connectedComponentIn_inter_eq_sUnion
    (fun C hC => by obtain ⟨_, hd⟩ := h𝒟.exists_isCell hC.1; exact hd.isConnected.isPreconnected)
    hcover x
  rw [inter_univ] at h
  refine h.trans (congrArg sUnion (Set.ext fun C =>
    ⟨fun hC => ⟨hC.1.1, hC.2⟩,
      fun hC => ⟨⟨hC.1, hC.2.trans (connectedComponentIn_subset A x)⟩, hC.2⟩⟩))

/-- Every connected component of a definable set is definable. -/
theorem Definable.connectedComponentIn {A : Set (Fin n → R)} (hA : S.Definable n A)
    (x : Fin n → R) : S.Definable n (_root_.connectedComponentIn A x) := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA
  rw [h𝒟.connectedComponentIn_eq_sUnion (fun C hC => hsub C hC ()) x, sUnion_eq_biUnion]
  exact Definable.biUnion (h𝒟.finite.subset (sep_subset _ _)) fun C hC => h𝒟.definable hC.1

/-- A definable set has only finitely many distinct connected components. -/
theorem Definable.finite_image_connectedComponentIn {A : Set (Fin n → R)} (hA : S.Definable n A) :
    (_root_.connectedComponentIn A '' A).Finite := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA
  have hcover : ⋃₀ {C ∈ 𝒟 | C ⊆ A} = A := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  rw [← hcover]
  exact (h𝒟.finite.subset (sep_subset _ _)).image_connectedComponentIn_sUnion
    (fun C hC => let ⟨_, hd⟩ := h𝒟.exists_isCell hC.1; hd.isConnected.isPreconnected)
    (hcover ▸ Subset.rfl)

/-- A definable set has finitely many connected components, as a `Finite` instance. -/
theorem Definable.finite_connectedComponents {A : Set (Fin n → R)} (hA : S.Definable n A) :
    Finite (ConnectedComponents A) :=
  finite_connectedComponents_iff_finite_image_connectedComponentIn.2
    hA.finite_image_connectedComponentIn

/-! ### Uniform bounds on the components of fibres -/

/-- **Uniform component bound for fibres.** For every definable family `A ⊆ Rᵐ⁺ⁿ`, there is a
natural number `N` such that every fibre `{y ∈ Rⁿ | Fin.append x y ∈ A}` has at most `N` distinct
connected components. -/
theorem Definable.exists_ncard_image_connectedComponentIn_fiber_le {A : Set (Fin (m + n) → R)}
    (hA : S.Definable (m + n) A) :
    ∃ N : ℕ, ∀ x : Fin m → R,
      (_root_.connectedComponentIn {y : Fin n → R | Fin.append x y ∈ A} ''
        {y : Fin n → R | Fin.append x y ∈ A}).ncard ≤ N := by
  let e : Fin (m + n) ≃ Fin (m + n) := finAddFlip.trans (finCongr (n.add_comm m))
  have he (x : Fin m → R) (y : Fin n → R) :
      (Fin.append y x ∘ Fin.cast (m.add_comm n)) ∘ e = Fin.append x y := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [e, Function.comp_def, Fin.cast_eq_cast]
  let A' : Set (Fin (m + n) → R) := (fun z => z ∘ e) ⁻¹' A
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition (fun _ : Unit => hA.preimage_comp e)
  let 𝒟₀ : Set (Set (Fin (m + n) → R)) := {C ∈ 𝒟 | C ⊆ A'}
  have h𝒟₀fin : 𝒟₀.Finite := h𝒟.finite.subset (sep_subset _ _)
  have hA'cover : ⋃₀ 𝒟₀ = A' := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  refine ⟨𝒟₀.ncard, fun x => ?_⟩
  let fiberOf : Set (Fin (m + n) → R) → Set (Fin n → R) :=
    fun C => {y | Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ C}
  have hfcover : ⋃₀ (fiberOf '' 𝒟₀) = {y | Fin.append x y ∈ A} := by
    ext y
    simp only [mem_sUnion, mem_image, exists_exists_and_eq_and, mem_ofPred_eq, fiberOf]
    have : (∃ C ∈ 𝒟₀, Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ C) ↔
        Fin.append y x ∘ Fin.cast (m.add_comm n) ∈ A' := by
      rw [← hA'cover, mem_sUnion]
    rw [this]
    simp [A', he]
  have hfconn : ∀ t ∈ fiberOf '' 𝒟₀, IsPreconnected t := by
    rintro _ ⟨C, hC, rfl⟩
    rcases (fiberOf C).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
    · rw [hemp]; exact isPreconnected_empty
    · obtain ⟨_, hd⟩ := h𝒟.exists_isCell hC.1
      obtain ⟨_, _, -, -, hfib⟩ := hd.exists_isCell_fiber
      have hx : x ∈ (fun z => z ∘ (Fin.addNat · n)) '' C :=
        ⟨Fin.append y x ∘ Fin.cast (m.add_comm n), hy, by
          ext i
          have hi : Fin.cast (m.add_comm n) (i.addNat n) = Fin.natAdd n i :=
            Fin.ext (by simp)
          dsimp only [Function.comp_def]
          rw [hi, Fin.append_right]⟩
      exact (hfib x hx).isConnected.isPreconnected
  rw [← hfcover]
  exact (ncard_image_connectedComponentIn_sUnion_le (h𝒟₀fin.image fiberOf) hfconn
    Subset.rfl).trans (ncard_image_le h𝒟₀fin)

/-- **Uniform component bound for fibres**, stated with `Nat.card (ConnectedComponents _)`. -/
theorem Definable.exists_natCard_connectedComponents_fiber_le {A : Set (Fin (m + n) → R)}
    (hA : S.Definable (m + n) A) :
    ∃ N : ℕ, ∀ x : Fin m → R,
      Nat.card (ConnectedComponents {y : Fin n → R | Fin.append x y ∈ A}) ≤ N := by
  obtain ⟨N, hN⟩ := hA.exists_ncard_image_connectedComponentIn_fiber_le
  refine ⟨N, fun x => ?_⟩
  let s := {y : Fin n → R | Fin.append x y ∈ A}
  have hrange : range (ConnectedComponents.carrierIn (s := s)) =
      _root_.connectedComponentIn s '' s := by
    rw [← (ConnectedComponents.surjective_coe (X := s)).range_comp ConnectedComponents.carrierIn,
      image_eq_range]
    simp [Function.comp_def]
  rw [← Set.ncard_univ, ← Set.ncard_image_of_injective univ ConnectedComponents.carrierIn_injective,
    image_univ, hrange]
  exact hN x

end Connected

/-! ### Definable paths -/

section Paths

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R] {S : OMinimalStructure R} {n d : ℕ}

/-- A definable continuous path on `[0, 1]`. -/
private abbrev IsDefinablePath (S : OMinimalStructure R) (C : Set (Fin n → R))
    (a b : Fin n → R) (γ : R → Fin n → R) : Prop :=
  S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
    ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b

omit [Field R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
private theorem definable_Icc_fin_one (S : OMinimalStructure R) (a b : R) :
    S.Definable 1 {t : Fin 1 → R | t 0 ∈ Icc a b} := by
  have h0 := definableFunOn_apply (S.definable_univ 1) 0
  have h1 := (definableFunOn_const (S.definable_univ 1) a).definable_inter_setOf_lt h0
  have h2 := (definableFunOn_const (S.definable_univ 1) a).definable_inter_setOf_eq h0
  have h3 := h0.definable_inter_setOf_lt (definableFunOn_const (S.definable_univ 1) b)
  have h4 := h0.definable_inter_setOf_eq (definableFunOn_const (S.definable_univ 1) b)
  convert (h1.union h2).inter (h3.union h4) using 1
  ext t
  simp [mem_Icc, le_iff_lt_or_eq]

omit [Field R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
private theorem definable_Ioc_fin_one (S : OMinimalStructure R) (a b : R) :
    S.Definable 1 {t : Fin 1 → R | t 0 ∈ Ioc a b} := by
  have h0 := definableFunOn_apply (S.definable_univ 1) 0
  have h1 := (definableFunOn_const (S.definable_univ 1) a).definable_inter_setOf_lt h0
  have h3 := h0.definable_inter_setOf_lt (definableFunOn_const (S.definable_univ 1) b)
  have h4 := h0.definable_inter_setOf_eq (definableFunOn_const (S.definable_univ 1) b)
  convert h1.inter (h3.union h4) using 1
  ext t
  simp [mem_Ioc, le_iff_lt_or_eq]

omit [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
private theorem definableFunOn_affine (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {A : Set (Fin 1 → R)} (hA : S.Definable 1 A)
    (c s : R) : S.DefinableFunOn (fun t : Fin 1 → R => c + s * t 0) A :=
  (definableFunOn_const hA c).add hadd
    ((definableFunOn_const hA s).mul hmul (definableFunOn_apply hA 0))

private theorem definablePath_symm (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : IsDefinablePath S C a b γ) :
    IsDefinablePath S C b a (fun t => γ (1 + (-1) * t)) := by
  have hmap : MapsTo (fun t : R => 1 + (-1) * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have haff : S.DefinableMapOn (fun t : Fin 1 → R => fun _ : Fin 1 => 1 + (-1) * t 0)
      {t | t 0 ∈ Icc 0 1} :=
    (definableMapOn_iff_forall_definableFunOn (definable_Icc_fin_one S 0 1)).2 fun _ =>
      definableFunOn_affine hadd hmul (definable_Icc_fin_one S 0 1) 1 (-1)
  refine ⟨hγ.1.comp haff (fun t ht => hmap ht),
    hγ.2.1.comp (by fun_prop) hmap, hγ.2.2.1.comp hmap, ?_, ?_⟩
  · simpa using hγ.2.2.2.2
  · simpa using hγ.2.2.2.1

private theorem definablePath_trans (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} {a b c : Fin n → R}
    {γ₁ γ₂ : R → Fin n → R} (h₁ : IsDefinablePath S C a b γ₁) (h₂ : IsDefinablePath S C b c γ₂) :
    IsDefinablePath S C a c (fun t => if t ≤ (2 : R)⁻¹ then γ₁ (2 * t) else γ₂ (2 * t + (-1))) := by
  let γ : R → Fin n → R := fun t => if t ≤ (2 : R)⁻¹ then γ₁ (2 * t) else γ₂ (2 * t + (-1))
  have hm₁ : MapsTo (fun t : R => 2 * t) (Icc 0 (2 : R)⁻¹) (Icc 0 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm₂ : MapsTo (fun t : R => 2 * t + (-1)) (Icc (2 : R)⁻¹ 1) (Icc 0 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdef₁ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 (2 : R)⁻¹} :=
    (h₁.1.comp ((definableMapOn_iff_forall_definableFunOn
      (definable_Icc_fin_one S 0 (2 : R)⁻¹)).2 fun _ =>
        definableFunOn_affine hadd hmul (definable_Icc_fin_one S 0 (2 : R)⁻¹) 0 2)
      (fun _ ht => by simpa using hm₁ ht)).congr fun _ ht => by simp [γ, ht.2]
  have hdef₂ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc (2 : R)⁻¹ 1} :=
    (h₂.1.comp ((definableMapOn_iff_forall_definableFunOn
      (definable_Ioc_fin_one S (2 : R)⁻¹ 1)).2 fun _ =>
        definableFunOn_affine hadd hmul (definable_Ioc_fin_one S (2 : R)⁻¹ 1) (-1) 2)
      (fun _ ht => by simpa [add_comm] using hm₂ ⟨ht.1.le, ht.2⟩)).congr fun _ ht => by
        simp [γ, not_le_of_gt ht.1, add_comm]
  have hcont₂ : ContinuousOn γ (Icc (2 : R)⁻¹ 1) :=
    (h₂.2.1.comp (by fun_prop) hm₂).congr fun t ht => by
      by_cases hle : t ≤ (2 : R)⁻¹
      · have heq : t = (2 : R)⁻¹ := hle.antisymm ht.1
        subst heq; norm_num [γ, h₁.2.2.2.2, h₂.2.2.2.1]
      · simp [γ, hle]
  have hIcc_eq : {t : Fin 1 → R | t 0 ∈ Icc 0 1} =
      {t | t 0 ∈ Icc 0 (2 : R)⁻¹} ∪ {t | t 0 ∈ Ioc (2 : R)⁻¹ 1} := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ => (le_or_gt (t 0) (2 : R)⁻¹).imp (⟨h0, ·⟩) (⟨·, h1⟩),
      fun h => h.elim (fun ⟨_, _⟩ => ⟨‹_›, by linarith⟩) fun ⟨_, _⟩ => ⟨by linarith, ‹_›⟩⟩
  have hU : Icc (0 : R) 1 = Icc 0 (2 : R)⁻¹ ∪ Icc (2 : R)⁻¹ 1 := by
    ext t; simp only [mem_union, mem_Icc]
    exact ⟨fun ⟨h0, h1⟩ => (le_total t (2 : R)⁻¹).imp (⟨h0, ·⟩) (⟨·, h1⟩),
      fun h => h.elim (fun ⟨_, _⟩ => ⟨‹_›, by linarith⟩) fun ⟨_, _⟩ => ⟨by linarith, ‹_›⟩⟩
  refine ⟨hIcc_eq ▸ hdef₁.union hdef₂,
    hU ▸ ((h₁.2.1.comp (by fun_prop) hm₁).congr fun _ ht => by simp [ht.2]).union_of_isClosed
      hcont₂ isClosed_Icc isClosed_Icc,
    fun t ht => by
      by_cases hle : t ≤ (2 : R)⁻¹
      · simp only [hle, ↓reduceIte]; exact h₁.2.2.1 (hm₁ ⟨ht.1, hle⟩)
      · simp only [hle, ↓reduceIte]; exact h₂.2.2.1 (hm₂ ⟨le_of_not_ge hle, ht.2⟩),
    by norm_num [γ, h₁.2.2.2.1], by norm_num [γ, h₂.2.2.2.2]⟩

omit [IsStrictOrderedRing R] [OrderTopology R] in
private theorem definablePath_const (S : OMinimalStructure R) {C : Set (Fin n → R)}
    {a : Fin n → R} (ha : a ∈ C) : IsDefinablePath S C a a (fun _ => a) :=
  ⟨definableMapOn_const (definable_Icc_fin_one S 0 1) a, continuousOn_const,
    fun _ _ => ha, rfl, rfl⟩

private theorem definablePath_vertical (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin (n + 1) → R)}
    {y : Fin n → R} (hord : {t : R | Fin.cons t y ∈ C}.OrdConnected)
    {u v : R} (hu : Fin.cons u y ∈ C) (hv : Fin.cons v y ∈ C) :
    IsDefinablePath S C (Fin.cons u y) (Fin.cons v y)
      (fun t => Fin.cons (u + (v + (-1) * u) * t) y) := by
  have hIcc := definable_Icc_fin_one S 0 1
  have hhead : S.DefinableFunOn (fun t : Fin 1 → R => u + (v + (-1) * u) * t 0)
      {t | t 0 ∈ Icc 0 1} := definableFunOn_affine hadd hmul hIcc u (v + (-1) * u)
  have htail : S.DefinableMapOn (fun _ : Fin 1 → R => y) {t | t 0 ∈ Icc 0 1} :=
    definableMapOn_const hIcc y
  refine ⟨hhead.definableMapOn_finCons htail, by fun_prop, fun t ht => ?_, by simp, by simp⟩
  have hmem : u + (v + (-1) * u) * t ∈ Icc (min u v) (max u v) := by
    have h0 : 0 ≤ t := ht.1
    have h1 : t ≤ 1 := ht.2
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]
      constructor <;> nlinarith
    · rw [min_eq_right hvu, max_eq_left hvu]
      constructor <;> nlinarith
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv] at hmem
    exact hord.out hu hv hmem
  · rw [min_eq_right hvu, max_eq_left hvu] at hmem
    exact hord.out hv hu hmem

private theorem exists_band_section (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {D : Set (Fin n → R)}
    (hD : S.Definable n D) {l u : Option ((Fin n → R) → R)}
    (hl : ∀ f ∈ l, S.DefinableFunOn f D ∧ ContinuousOn f D)
    (hu : ∀ g ∈ u, S.DefinableFunOn g D ∧ ContinuousOn g D)
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ y ∈ D, f y < g y) :
    ∃ s : (Fin n → R) → R, S.DefinableFunOn s D ∧ ContinuousOn s D ∧
      ∀ y ∈ D, (∀ f ∈ l, f y < s y) ∧ ∀ g ∈ u, s y < g y := by
  cases l with
  | none =>
    cases u with
    | none => exact ⟨fun _ => 0, definableFunOn_const hD 0, continuousOn_const, by simp⟩
    | some g =>
      obtain ⟨hg, hgc⟩ := hu g rfl
      refine ⟨fun y => g y + (-1), hg.add hadd (definableFunOn_const hD (-1)),
        hgc.add continuousOn_const, fun _ _ => by simp⟩
  | some f =>
    obtain ⟨hf, hfc⟩ := hl f rfl
    cases u with
    | none =>
      refine ⟨fun y => f y + 1, hf.add hadd (definableFunOn_const hD 1),
        hfc.add continuousOn_const, fun _ _ => by simp⟩
    | some g =>
      obtain ⟨hg, hgc⟩ := hu g rfl
      refine ⟨fun y => (2 : R)⁻¹ * (f y + g y),
        (definableFunOn_const hD (2 : R)⁻¹).mul hmul (hf.add hadd hg),
        continuousOn_const.mul (hfc.add hgc), fun y hy => ?_⟩
      have hfg := hlu f rfl g rfl y hy
      simp only [Option.mem_def, Option.some.injEq]
      refine ⟨fun _ h => by subst h; linarith, fun _ h => by subst h; linarith⟩

private theorem IsCell.exists_definablePath_of_open
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {C : Set (Fin d → R)} (h : S.IsCell d d C) {a b : Fin d → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin d → R, IsDefinablePath S C a b γ := by
  induction d with
  | zero =>
    have heq : a = b := Subsingleton.elim a b
    subst heq
    exact ⟨fun _ => a, definablePath_const S ha⟩
  | succ d ih =>
    cases h with
    | graph _ hD _ _ => exfalso; have := hD.dim_le; omega
    | @band _ _ D l u hD hl hu hlu =>
      obtain ⟨s, hs, hsc, hsband⟩ := exists_band_section hadd hmul hD.definable hl hu hlu
      obtain ⟨δ, hδ⟩ := ih hD ha.1 hb.1
      let C : Set (Fin (d + 1) → R) := {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)}
      have hcell : S.IsCell (d + 1) (d + 1) C := IsCell.band l u hD hl hu hlu
      have hs_mem {y : Fin d → R} (hy : y ∈ D) : Fin.cons (s y) y ∈ C :=
        ⟨by simpa using hy, by simpa using (hsband y hy).1, by simpa using (hsband y hy).2⟩
      have hγ₁ := definablePath_vertical hadd hmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail a))
        (by rw [Fin.cons_self_tail]; exact ha) (hs_mem ha.1)
      rw [Fin.cons_self_tail] at hγ₁
      have hγ₂ : IsDefinablePath S C (Fin.cons (s (Fin.tail a)) (Fin.tail a))
          (Fin.cons (s (Fin.tail b)) (Fin.tail b)) (fun t => Fin.cons (s (δ t)) (δ t)) := by
        refine ⟨(hs.comp hδ.1 (fun _ ht => hδ.2.2.1 ht)).definableMapOn_finCons hδ.1,
          (hsc.comp hδ.2.1 hδ.2.2.1).finCons (π := fun _ => R) hδ.2.1,
          fun t ht => hs_mem (hδ.2.2.1 ht), by simp [hδ.2.2.2.1], by simp [hδ.2.2.2.2]⟩
      have hγ₃ := definablePath_vertical hadd hmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail b))
        (hs_mem hb.1) (by rw [Fin.cons_self_tail]; exact hb)
      rw [Fin.cons_self_tail] at hγ₃
      exact ⟨_, definablePath_trans hadd hmul (definablePath_trans hadd hmul hγ₁ hγ₂) hγ₃⟩

/-- **Cells are definably path connected.** Over an ordered field carrying an o-minimal structure
in which addition and multiplication are definable, any two points of a cell are joined by a
continuous definable path `γ : [0, 1] → C`. -/
theorem IsCell.exists_definableMapOn_Icc (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} (h : S.IsCell n d C)
    {a b : Fin n → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin n → R,
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨ι, -, hopen, -, g, hg, hgc, hgC⟩ := h.exists_isOpen_image_comp
  obtain ⟨δ, hδ⟩ := hopen.exists_definablePath_of_open hadd hmul
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  have hmaps : MapsTo g ((fun x => x ∘ ι) '' C) C := LeftInvOn.mapsTo hgC (surjOn_image _ _)
  exact ⟨fun t => g (δ t), hg.comp hδ.1 (fun _ ht => hδ.2.2.1 ht), hgc.comp hδ.2.1 hδ.2.2.1,
    hmaps.comp hδ.2.2.1, by simp [hδ.2.2.2.1, hgC a ha], by simp [hδ.2.2.2.2, hgC b hb]⟩

/-- Extending a continuous curve `η : (0, ε) → Rⁿ` tending to `p` as `t → 0⁺` by `p` at `0` and
`η c` on `[c, 1]` yields a continuous map on `[0, 1]`. -/
private theorem continuousOn_extend_Icc {p : Fin n → R} {ε c : R} {η : R → Fin n → R}
    (hcpos : 0 < c) (hcε : c < ε) (hcle : c ≤ 1) (hηcont : ContinuousOn η (Ioo 0 ε))
    (hηtend : Tendsto η (𝓝[>] 0) (𝓝 p)) :
    ContinuousOn (fun t => if t = 0 then p else if t ≤ c then η t else η c) (Icc 0 1) := by
  let γ : R → Fin n → R := fun t => if t = 0 then p else if t ≤ c then η t else η c
  have hleft : ContinuousOn γ (Icc 0 c) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, ContinuousWithinAt, show γ 0 = p by simp [γ], tendsto_iff_eventually]
      intro P hP
      have h1 := eventually_nhdsWithin_iff.1 (hηtend.eventually hP)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hxc
      rcases hxc.1.eq_or_lt with rfl | hxp
      · simpa [γ] using hP.self_of_nhds
      · simpa [γ, hxp.ne', hxc.2] using hx hxp
    · have hcw : ContinuousWithinAt η (Icc 0 c) t :=
        (hηcont.continuousAt (Ioo_mem_nhds hpos (ht.2.trans_lt hcε))).continuousWithinAt
      refine hcw.congr_of_eventuallyEq ?_ (by simp [γ, hpos.ne', ht.2])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hpos.ne'), self_mem_nhdsWithin]
        with x hx0 hxc
      simp [γ, hx0, hxc.2]
  have hright : ContinuousOn γ (Icc c 1) :=
    (continuousOn_const (c := η c)).congr fun t ht => by
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [γ, hcpos.ne']
      · simp [γ, (hcpos.trans hlt).ne', not_le_of_gt hlt]
  have hU : Icc (0 : R) 1 = Icc 0 c ∪ Icc c 1 := by
    ext t; simp only [mem_union, mem_Icc]
    exact ⟨fun ⟨h0, h1⟩ => (le_total t c).imp (⟨h0, ·⟩) (⟨·, h1⟩),
      fun h => h.elim (fun ⟨_, _⟩ => ⟨‹_›, by linarith⟩) fun ⟨_, _⟩ => ⟨by linarith, ‹_›⟩⟩
  exact hU ▸ hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

private theorem exists_definablePath_of_mem_closure (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {D : Set (Fin n → R)} (hD : S.Definable n D) {p : Fin n → R} (hp : p ∈ closure D) :
    ∃ q ∈ D, ∃ γ : R → Fin n → R, IsDefinablePath S (insert p D) p q γ := by
  obtain ⟨ε, hε, η, hηdef, hηcont, hηmaps, hηtend⟩ := exists_tendsto_of_mem_closure hadd hD hp
  let c : R := min ((2 : R)⁻¹ * ε) 1
  have hcpos : 0 < c := lt_min (mul_pos (by norm_num) hε) zero_lt_one
  have hcε : c < ε := (min_le_left _ _).trans_lt (by linarith)
  have hcle : c ≤ 1 := min_le_right _ _
  let γ : R → Fin n → R := fun t => if t = 0 then p else if t ≤ c then η t else η c
  have h0def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 = 0} :=
    (definableMapOn_const (S.definable_setOf_eq_const 0 0) p).congr fun t ht => by
      have ht0 : t 0 = 0 := ht
      simp only [γ, ht0, ↓reduceIte]
  have h1def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc 0 c} :=
    (hηdef.mono (definable_Ioc_fin_one S 0 c) fun _ ht => ⟨ht.1, ht.2.trans_lt hcε⟩).congr
      fun _ ht => by simp [γ, ht.1.ne', ht.2]
  have h2def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc c 1} :=
    (definableMapOn_const (definable_Ioc_fin_one S c 1) (η c)).congr
      fun _ ht => by simp [γ, (hcpos.trans ht.1).ne', not_le_of_gt ht.1]
  have hIcc_eq : {t : Fin 1 → R | t 0 ∈ Icc 0 1} =
      ({t | t 0 = 0} ∪ {t | t 0 ∈ Ioc 0 c}) ∪ {t | t 0 ∈ Ioc c 1} := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨h0, h1⟩
      rcases h0.eq_or_lt with h | h
      · exact .inl (.inl h.symm)
      · exact (le_or_gt (t 0) c).imp (fun hc => .inr ⟨h, hc⟩) (⟨·, h1⟩)
    · rintro ((h | ⟨h0, hc⟩) | ⟨hc, h1⟩)
      · rw [h]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨h0.le, hc.trans hcle⟩
      · exact ⟨(hcpos.trans hc).le, h1⟩
  refine ⟨η c, hηmaps ⟨hcpos, hcε⟩, γ, hIcc_eq ▸ (h0def.union h1def).union h2def,
    continuousOn_extend_Icc hcpos hcε hcle hηcont hηtend, fun t ht => ?_,
    by simp [γ], ?_⟩
  · by_cases h0 : t = 0
    · simp [γ, h0]
    · by_cases hc : t ≤ c
      · simp only [γ, h0, hc, ↓reduceIte]
        exact .inr (hηmaps ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), hc.trans_lt hcε⟩)
      · simp only [γ, h0, hc, ↓reduceIte]; exact .inr (hηmaps ⟨hcpos, hcε⟩)
  · rcases hcle.eq_or_lt with h1 | hlt
    · simp [γ, h1]
    · simp [γ, not_le_of_gt hlt]

private theorem exists_definablePath_of_closure_adj
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {A B X : Set (Fin n → R)} (hA : S.Definable n A) (hB : S.Definable n B)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hadj : (A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ γ : R → Fin n → R, IsDefinablePath S X x y γ := by
  rcases hadj with ⟨p, hpA, hpB⟩ | ⟨p, hpB, hpA⟩
  · obtain ⟨q, hqB, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hB hpB
    exact ⟨p, hpA, q, hqB, γ, hγ.1, hγ.2.1,
      hγ.2.2.1.mono_right (insert_subset (hAX hpA) hBX), hγ.2.2.2⟩
  · obtain ⟨q, hqA, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hA hpA
    have hsym := definablePath_symm hadd hmul hγ
    exact ⟨q, hqA, p, hpB, _, hsym.1, hsym.2.1,
      hsym.2.2.1.mono_right (insert_subset (hBX hpB) hAX), hsym.2.2.2⟩

/-- **Connected definable sets are definably path connected.** Over an ordered field carrying an
o-minimal structure in which addition and multiplication are definable, any two points of a
connected definable set `X` are joined by a continuous definable path `γ : [0, 1] → X`. -/
theorem Definable.exists_definableMapOn_Icc_of_isPreconnected
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {X : Set (Fin n → R)} (hX : S.Definable n X) (hXc : IsPreconnected X)
    {a b : Fin n → R} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ γ : R → Fin n → R,
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hX
  let 𝒟₀ : Set (Set (Fin n → R)) := {C ∈ 𝒟 | C ⊆ X}
  have hcover : ⋃₀ 𝒟₀ = X := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  obtain ⟨Ca, hCa𝒟, haCa⟩ := h𝒟.exists_mem a
  obtain ⟨Cb, hCb𝒟, hbCb⟩ := h𝒟.exists_mem b
  have hCa : Ca ∈ 𝒟₀ := ⟨hCa𝒟, (hsub Ca hCa𝒟 ()).resolve_right
    (not_disjoint_iff.2 ⟨a, haCa, ha⟩)⟩
  have hCb : Cb ∈ 𝒟₀ := ⟨hCb𝒟, (hsub Cb hCb𝒟 ()).resolve_right
    (not_disjoint_iff.2 ⟨b, hbCb, hb⟩)⟩
  have hchain := reflTransGen_closure_inter_of_isPreconnected_sUnion
    (h𝒟.finite.subset (sep_subset _ _)) (hcover.symm ▸ hXc) hCa hCb ⟨a, haCa⟩ ⟨b, hbCb⟩
  have hjoinCell {A : Set (Fin n → R)} (hA : A ∈ 𝒟₀) {x y : Fin n → R} (hx : x ∈ A) (hy : y ∈ A) :
      ∃ γ : R → Fin n → R, IsDefinablePath S X x y γ := by
    obtain ⟨_, hd⟩ := h𝒟.exists_isCell hA.1
    obtain ⟨γ, hγ1, hγ2, hγ3, hγ4, hγ5⟩ := hd.exists_definableMapOn_Icc hadd hmul hx hy
    exact ⟨γ, hγ1, hγ2, hγ3.mono_right hA.2, hγ4, hγ5⟩
  have hwalk : ∀ {C : Set (Fin n → R)},
      Relation.ReflTransGen (fun A B => A ∈ 𝒟₀ ∧ B ∈ 𝒟₀ ∧
        ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)) Ca C →
      ∀ y ∈ C, ∃ γ : R → Fin n → R, IsDefinablePath S X a y γ := by
    intro C hC
    induction hC with
    | refl => exact fun _ hy => hjoinCell hCa haCa hy
    | @tail B C _ hBC ih =>
      intro y hyC
      obtain ⟨x, hxB, z, hzC, γ₁, hγ₁⟩ := exists_definablePath_of_closure_adj hadd hmul
        (h𝒟.definable hBC.1.1) (h𝒟.definable hBC.2.1.1) hBC.1.2 hBC.2.1.2 hBC.2.2
      obtain ⟨γ₀, hγ₀⟩ := ih x hxB
      obtain ⟨γ₂, hγ₂⟩ := hjoinCell hBC.2.1 hzC hyC
      exact ⟨_, definablePath_trans hadd hmul (definablePath_trans hadd hmul hγ₀ hγ₁) hγ₂⟩
  exact hwalk hchain b hbCb

end Paths

end TauCeti.OMinimalStructure

/-! ### Exports for first-order o-minimal expansions of `ℝ` -/

namespace TauCeti.IsOMinimalExpansion

open FirstOrder FirstOrder.Language

variable {L : Language} [L.Structure ℝ] {m n : ℕ}

/-- Every connected component of a definable subset of `ℝⁿ` is definable. -/
theorem definable_connectedComponentIn (hL : IsOMinimalExpansion L) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) (x : Fin n → ℝ) :
    (univ : Set ℝ).Definable L (connectedComponentIn A x) :=
  hL.definable_toOMinimalStructure_iff.1 <|
    (hL.definable_toOMinimalStructure_iff.2 hA).connectedComponentIn x

/-- A definable subset of `ℝⁿ` has only finitely many distinct connected components. -/
theorem finite_image_connectedComponentIn (hL : IsOMinimalExpansion L) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) : (connectedComponentIn A '' A).Finite :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_image_connectedComponentIn

/-- A definable subset of `ℝⁿ` has finitely many connected components. -/
theorem finite_connectedComponents (hL : IsOMinimalExpansion L) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) : Finite (ConnectedComponents A) :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_connectedComponents

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`. -/
theorem exists_ncard_image_connectedComponentIn_fiber_le (hL : IsOMinimalExpansion L)
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      (connectedComponentIn {y : Fin n → ℝ | Fin.append x y ∈ A} ''
        {y : Fin n → ℝ | Fin.append x y ∈ A}).ncard ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_ncard_image_connectedComponentIn_fiber_le

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`, stated with
`Nat.card (ConnectedComponents _)`. -/
theorem exists_natCard_connectedComponents_fiber_le (hL : IsOMinimalExpansion L)
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      Nat.card (ConnectedComponents {y : Fin n → ℝ | Fin.append x y ∈ A}) ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_natCard_connectedComponents_fiber_le

/-- **Connected definable sets are definably path connected** in any o-minimal expansion of `ℝ`:
any two points of a connected definable set `X ⊆ ℝⁿ` are joined by a continuous path `[0, 1] → X`
extending to a map definable with real parameters in `L`. -/
theorem exists_definableMap_Icc_of_isPreconnected (hL : IsOMinimalExpansion L)
    {X : Set (Fin n → ℝ)} (hX : (univ : Set ℝ).Definable L X) (hXc : IsPreconnected X)
    {a b : Fin n → ℝ} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ γ : ℝ → Fin n → ℝ,
      (univ : Set ℝ).DefinableMap L (fun t : Fin 1 → ℝ => γ (t 0)) ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = a ∧ γ 1 = b := by
  let S := hL.toOMinimalStructure
  obtain ⟨γ, hγdef, hγcont, hγmaps, hγ0, hγ1⟩ :=
    OMinimalStructure.Definable.exists_definableMapOn_Icc_of_isPreconnected
      hL.definable_add_toOMinimalStructure hL.definable_mul_toOMinimalStructure
      (hL.definable_toOMinimalStructure_iff.2 hX) hXc ha hb
  have hex : ∀ i : Fin n, ∃ g : ℝ → ℝ, S.DefinableFunOn (fun t : Fin 1 → ℝ => g (t 0)) univ ∧
      EqOn g (fun t => γ t i) (Icc 0 1) := fun i =>
    (hγdef.definableFunOn_apply i).exists_eqOn_univ_one
  choose g hgdef hgeq using hex
  refine ⟨fun t i => g i t, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hgi := OMinimalStructure.definableFunOn_iff_tail.1 (hgdef i)
    rw [hL.definable_toOMinimalStructure_iff] at hgi
    exact Set.definableFun_iff_definable_setOf_eq_tail.2
      (by simpa only [mem_univ, true_and] using hgi)
  · exact hγcont.congr fun t ht => funext fun i => hgeq i ht
  · intro t ht
    have h : (fun i => g i t) = γ t := funext fun i => hgeq i ht
    simpa [h] using hγmaps ht
  · exact funext fun i => (hgeq i ⟨le_rfl, zero_le_one⟩).trans (congrFun hγ0 i)
  · exact funext fun i => (hgeq i ⟨zero_le_one, le_rfl⟩).trans (congrFun hγ1 i)

/-- Every connected definable subset of `ℝⁿ` in an o-minimal expansion of `ℝ` is path connected. -/
theorem isPathConnected_of_isConnected (hL : IsOMinimalExpansion L) {X : Set (Fin n → ℝ)}
    (hX : (univ : Set ℝ).Definable L X) (hXc : IsConnected X) : IsPathConnected X := by
  obtain ⟨a, ha⟩ := hXc.nonempty
  refine ⟨a, ha, fun {b} hb => ?_⟩
  obtain ⟨γ, -, hγcont, hγmaps, hγ0, hγ1⟩ :=
    hL.exists_definableMap_Icc_of_isPreconnected hX hXc.isPreconnected ha hb
  exact ⟨⟨⟨fun t => γ t, hγcont.comp_continuous continuous_subtypeVal fun t => t.property⟩,
    hγ0, hγ1⟩, fun t => hγmaps t.property⟩

end TauCeti.IsOMinimalExpansion
