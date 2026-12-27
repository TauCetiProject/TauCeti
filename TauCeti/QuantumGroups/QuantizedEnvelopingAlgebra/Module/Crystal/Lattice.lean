/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
public import TauCeti.RepresentationTheory.Crystal.Basis.Lattice
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Kashiwara's lattices in highest-weight modules

Let `M` be an integrable module over `U = QuantizedEnvelopingAlgebra D q`, for `q` generic (nonzero
and not a root of unity) in a field `K`, and let `O` be a ring with a map to `K`. For a vector
`u ∈ M`, let `L` be the smallest `O`-submodule of `M` that contains `u` and is stable under
Kashiwara's lowering operators `kashiwaraF`. If `O` is local with maximal ideal `𝔪`, let `B` be the
set of the nonzero classes in `L / 𝔪 L` of the words in the operators `kashiwaraF` on `u`.

For `M = V(λ)`, the highest vector `u = u_λ`, the field `K = ℚ(v)` with `q = v`, and the ring `O` of
rational functions regular at `v = 0`, these are Kashiwara's lattice `L(λ)` and his set `B(λ)`. He
proves that they form a crystal basis of `V(λ)`. This file proves the part of that statement which
does not involve the raising operators, for every Cartan datum and every valuation ring `O ⊆ K`: if
`u` has weight `λ`, then `L` is free, it is the sum of its weight pieces, these are finitely
generated, and `L_λ = O u`; and if `u` is a highest-weight vector that generates `M`, then `L` spans
`M` over `K`. The stability of `L` under the raising operators and the linear independence of `B`
are not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.kashiwaraLattice`: the lattice `L`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.kashiwaraClasses`: the set `B`.

## Main results

The following are in the namespace `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable`.

* `span_kashiwaraLattice_eq_top`: `L` spans a highest-weight module.
* `kashiwaraLattice_le_iSup_inf`, `fg_kashiwaraLattice_inf_weightSpace`, `free_kashiwaraLattice`:
  the weight pieces of `L`, and freeness.
* `kashiwaraLattice_inf_weightSpace_self`, `mk_self_mem_kashiwaraClasses`: `L_λ = O u`, and the
  class of `u ≠ 0` is in `B`.
* `map_kashiwaraLattice`: `U`-linear maps carry the lattice of `u` onto the lattice of its image.
* `kashiwaraLattice_eq_span_of_subsingleton`: if there is one simple root and `E u = 0`, then `L` is
  spanned by the vectors `f^(n) u`, where `f = F K`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §2.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.3.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open Module IsLocalRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  (O : Type*) [CommRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]

namespace IsIntegrable

variable (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)

local notation "𝐟" => fun j =>
  kashiwaraF D q M j (hM.isIntegrableAlong (singleton j)) (hq.pow (D.symmetrizer_pos j))

/-- **Kashiwara's lattice**: the `O`-span of the words in the operators `kashiwaraF` on a vector `u`
of an integrable module, for generic `q`. For the highest vector of `V(λ)` it is `L(λ)`. -/
noncomputable abbrev kashiwaraLattice (u : M) : Submodule O M :=
  crystalLattice O 𝐟 u

/-- **Kashiwara's set `B`**: the nonzero classes modulo `𝔪 L` of the words in the operators
`kashiwaraF` on a vector `u` of an integrable module, where `L` is Kashiwara's lattice of `u` and
`𝔪` is the maximal ideal of the local ring `O`. For the highest vector of `V(λ)` it is `B(λ)`. -/
noncomputable abbrev kashiwaraClasses [IsLocalRing O] (u : M) :
    Set (hM.kashiwaraLattice O hq u ⧸
      (maximalIdeal O • ⊤ : Submodule O (hM.kashiwaraLattice O hq u))) :=
  crystalClasses O 𝐟 u

/-- A `U`-linear map carries Kashiwara's lattice of `u` onto that of the image of `u`. -/
theorem map_kashiwaraLattice {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    [Module O N] [IsScalarTower O K N] (hN : IsIntegrable D q N)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (u : M) :
    (hM.kashiwaraLattice O hq u).map ((g.restrictScalars K).restrictScalars O) =
      hN.kashiwaraLattice O hq (g u) :=
  TauCeti.map_crystalLattice (g.restrictScalars K) fun _ _ => map_kashiwaraF _ _ _ g _

/-! ### The weight pieces -/

section Weight

variable {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam)
include hu

/-- Kashiwara's lattice of a weight vector is the sum of its weight pieces. -/
theorem kashiwaraLattice_le_iSup_inf :
    hM.kashiwaraLattice O hq u ≤
      ⨆ μ, hM.kashiwaraLattice O hq u ⊓ (weightSpace D q M μ).restrictScalars O :=
  crystalLattice_le_iSup_inf (P := weightSpace D q M)
    (fun _ _ _ hx => kashiwaraF_mem_weightSpace _ _ hx) hu

/-- The weight pieces of Kashiwara's lattice of a weight vector are finitely generated. -/
theorem fg_kashiwaraLattice_inf_weightSpace (μ : X) :
    (hM.kashiwaraLattice O hq u ⊓ (weightSpace D q M μ).restrictScalars O).FG :=
  fg_crystalLattice_inf (P := weightSpace D q M)
    (fun _ _ _ hx => kashiwaraF_mem_weightSpace _ _ hx) hu
    (iSupIndep_weightSpace hq) D.linearIndependent_root μ

/-- For `u ∈ M_λ`, the piece of weight `λ` of Kashiwara's lattice of `u` is `O u`. -/
theorem kashiwaraLattice_inf_weightSpace_self :
    hM.kashiwaraLattice O hq u ⊓ (weightSpace D q M lam).restrictScalars O =
      Submodule.span O {u} :=
  crystalLattice_inf_self_eq_span_singleton (P := weightSpace D q M)
    (fun _ _ _ hx => kashiwaraF_mem_weightSpace _ _ hx) hu
    (iSupIndep_weightSpace hq) D.linearIndependent_root

/-- **Kashiwara's lattice of a weight vector is free** over a valuation ring that embeds into
`K`. -/
theorem free_kashiwaraLattice [IsDomain O] [ValuationRing O] [FaithfulSMul O K] :
    Module.Free O (hM.kashiwaraLattice O hq u) :=
  free_crystalLattice (P := weightSpace D q M)
    (fun _ _ _ hx => kashiwaraF_mem_weightSpace _ _ hx) hu
    (iSupIndep_weightSpace hq) D.linearIndependent_root

/-- The class of a nonzero weight vector `u` is one of Kashiwara's classes. -/
theorem mk_self_mem_kashiwaraClasses [IsLocalRing O] (hu0 : u ≠ 0) :
    Submodule.Quotient.mk ⟨u, self_mem_crystalLattice⟩ ∈ hM.kashiwaraClasses O hq u :=
  mk_self_mem_crystalClasses (P := weightSpace D q M)
    (fun _ _ _ hx => kashiwaraF_mem_weightSpace _ _ hx) hu
    (iSupIndep_weightSpace hq) D.linearIndependent_root hu0

end Weight

/-! ### The lattice of a highest-weight vector -/

section HighestWeight

variable {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam)

include hu in
/-- In a highest-weight module, the space of weight `μ` is spanned by the `F`-words of weight
`μ`. -/
private theorem weightSpace_eq_span_list_prod_f_smul (hq : IsGenericQuantumParameter q)
    (he : ∀ i, e D q i • u = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {u} = ⊤) (μ : X) :
    weightSpace D q M μ = Submodule.span K
      ((fun w : List ι => (w.map (f D q)).prod • u) '' {w | lam - (w.map D.root).sum = μ}) := by
  have hw (w : List ι) : (w.map fun i => Algebra.lsmul K K M (f D q i)).prod u =
      (w.map (f D q)).prod • u := by
    induction w with
    | nil => simp
    | cons i w ih => simp [ih, mul_smul]
  have h := crystalLattice_inf_eq_span (O := K) (F := fun i => Algebra.lsmul K K M (f D q i))
    (P := weightSpace D q M) (α := D.root)
    (fun i _ _ hx => f_smul_mem_weightSpace hx i) hu (iSupIndep_weightSpace hq) μ
  simp only [crystalLattice_def, hw, span_list_prod_f_smul_eq_top hu he hspan, top_inf_eq] at h
  exact h

omit [Algebra O K] [IsScalarTower O K M] in
include hu in
/-- **Kashiwara's lattice of a highest-weight vector that generates the module spans the module**
over `K`. -/
theorem span_kashiwaraLattice_eq_top (he : ∀ i, e D q i • u = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {u} = ⊤) :
    Submodule.span K (hM.kashiwaraLattice O hq u : Set M) = ⊤ := by
  set S := crystalLattice K 𝐟 u
  have hS : S ≤ Submodule.span K (hM.kashiwaraLattice O hq u : Set M) := by
    rw [show S = _ from crystalLattice_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨w, rfl⟩
    exact list_prod_apply_mem_crystalLattice w
  refine top_le_iff.mp (le_trans ?_ hS)
  -- By induction on `n`, `S` contains the weight spaces of the `F`-words of length `n`: such a
  -- space is a sum of images of `Fᵢ` on spaces of words of length `n - 1`, and `Fᵢ` has the same
  -- image there as `kashiwaraF`.
  have key (n : ℕ) (w : List ι) (hn : w.length = n) :
      weightSpace D q M (lam - (w.map D.root).sum) ≤ S := by
    induction n generalizing w with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp hn
      rw [List.map_nil, List.sum_nil, sub_zero,
        weightSpace_self_of_span_singleton_eq_top hq hu he hspan,
        Submodule.span_singleton_le_iff_mem]
      exact self_mem_crystalLattice
    | succ n ih =>
      rw [weightSpace_eq_span_list_prod_f_smul hu hq he hspan, Submodule.span_le]
      rintro _ ⟨w', hw', rfl⟩
      have hlen : w'.length = n + 1 := hn ▸
        (D.linearIndependent_root.sum_map_eq_sum_map_iff.mp (sub_right_injective hw')).length_eq
      obtain ⟨i, w'', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      have hmem := Submodule.mem_map_of_mem (f := Algebra.lsmul K K M (f D q i))
        (list_prod_f_smul_mem_weightSpace hu w'')
      rw [← map_kashiwaraF_weightSpace (hM.isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i))] at hmem
      obtain ⟨y, hy, hyw⟩ := hmem
      have := apply_mem_crystalLattice i (ih w'' (by simpa using hlen) hy)
      rw [hyw] at this
      simpa [mul_smul] using this
  rw [← span_list_prod_f_smul_eq_top hu he hspan, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact key _ w rfl (list_prod_f_smul_mem_weightSpace hu w)

omit [Algebra O K] [IsScalarTower O K M] in
/-- If there is only one simple root and `E u = 0`, Kashiwara's lattice of `u` is spanned by the
vectors `f^(n) u`, where `f = F K`. -/
theorem kashiwaraLattice_eq_span_of_subsingleton [Subsingleton ι] {i : ι} {u : M}
    (he : e D q i • u = 0) :
    hM.kashiwaraLattice O hq u = Submodule.span O (Set.range fun n : ℕ =>
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • u) := by
  have hw (n : ℕ) : ((List.replicate n i).map 𝐟).prod u =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
        kashiwaraF_quantumDividedPower_smul _ _ he]
  rw [kashiwaraLattice, crystalLattice_def]
  refine congrArg _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨w, rfl⟩
    refine ⟨w.length, ?_⟩
    dsimp only
    rw [← hw, ← List.eq_replicate_of_mem fun j _ => Subsingleton.elim j i]
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, hw n⟩

end HighestWeight

end IsIntegrable

/-- **The lattice `L(λ)` spans `V(λ)`** over `K`, for generic `q`. -/
theorem IrreducibleIntegrable.span_kashiwaraLattice_highestVector {lam : X}
    (hq : IsGenericQuantumParameter q) :
    Submodule.span K ((isIntegrable_irreducibleIntegrable hq).kashiwaraLattice O hq
      (highestVector D q lam) : Set (IrreducibleIntegrable D q lam)) = ⊤ :=
  (isIntegrable_irreducibleIntegrable hq).span_kashiwaraLattice_eq_top O hq
    highestVector_mem_weightSpace e_smul_highestVector span_highestVector

end TauCeti.QuantizedEnvelopingAlgebra
