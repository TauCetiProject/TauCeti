/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Frobenius
public import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.RootDatum
public import TauCeti.GroupTheory.FixedPointCandidate
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeC.Index

/-!
# The standard symplectic carrier and the candidate group of a validated type-`C` index

The type-`C` branch of the classification list is built on the type-`C` diagram of rank `n`, and
Tau Ceti's explicit full-weight Chevalley carrier for that diagram is `TauCeti.SpStd.groupScheme`,
the Kostant toral closure of the standard representation of `sp_(2n)` inside `GL_(2n)` over `ℤ`.
This file attaches that carrier to a validated type-`C` index: the group of algebraic-closure-valued
points of the carrier at the index's rank, its Bourbaki-numbered simple root subgroups, and the
reading of their root characters in the type-`C` root datum the index names.

The carrier also has a `q`-power Frobenius, where `q` is the field order recorded by the index: the
endomorphism of its point group raising every matrix entry to the `q`-th power. This file records
that entrywise action, the equations it satisfies on the numbered simple-root subgroups and on the
split weight torus, where it raises the subgroup parameter and every torus coordinate to the `q`-th
power, and the description of its fixed points as the carrier points all of whose matrix entries lie
in the field of `q` elements inside the closure.

The carrier is indexed by `n` in the spelling `C (n + 1)`, so a validated index of rank `r` uses
the carrier at `TauCeti.TypeCLieIndex.carrierRank`, which is `r - 1`. That subtraction is harmless
because `TauCeti.TypeCLieIndex.three_le_rank` bounds the rank below by three:
`TauCeti.TypeCLieIndex.carrierRank_add_one` recovers `r`, and every numbered object below is indexed
by `Fin d.1.rank`, the upstream Bourbaki index type of the index's own Dynkin type, rather than by a
node of the carrier. The two numberings agree node for node, so
`TauCeti.TypeCLieIndex.carrierNode` is the rank identification and nothing more; that is what
`TauCeti.TypeCLieIndex.rootGeneratorWeight_carrierNode_eq_root_simpleIndex` records, reading the
character of the `i`-th raising subgroup as the `i`-th simple root of the type-`C` root datum the
index names.

The rank-two member of the same carrier family is *not* reached from here. `TauCeti.DynkinType.C 2`
is not a valid Dynkin type, the rank-two root system being carried by `B 2`, and correspondingly a
validated type-`C` index has rank at least three. The rank-two carrier serves the Suzuki family
instead, in `TauCeti/GroupTheory/SpecificGroups/CFSG/TypeB/Two/Basic.lean`, where the node
correspondence
acquires the swap of the two Bourbaki nodes.

The family is untwisted, so its Steinberg endomorphism is that Frobenius outright:
`TauCeti.TypeCLieIndex.diagramPerm_eq_one` records that the diagram permutation attached to the
index is trivial, and `TauCeti.TypeCLieIndex.steinberg` is the Frobenius read as the Steinberg map.
The candidate group of the family is then the derived subgroup of the Steinberg fixed points modulo
the centre of that derived subgroup,

```text
H_d = fixedSubgroup d.steinberg,        d.Group = [H_d, H_d] / Z([H_d, H_d]).
```

Nothing here asserts that the carrier is reductive, that its weight torus is maximal, or that its
point group or any group formed from it is finite, perfect, or simple. The identification of its
points with the points of the symplectic group scheme over `ℤ`, matching the numbered simple-root
subgroups and intertwining the Steinberg endomorphism with entrywise Frobenius, is
`TauCeti.TypeCLieIndex.carrierEquivPinned` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeC.Agreement`.

## Main declarations

* `TauCeti.TypeCLieIndex.AmbientGroup`: the algebraic-closure-valued points of the standard
  symplectic carrier at the index's rank.
* `TauCeti.TypeCLieIndex.simpleRootSubgroup`: its positive simple-root subgroup at a
  Bourbaki-numbered node, with
  `TauCeti.TypeCLieIndex.rootGeneratorWeight_carrierNode_eq_root_simpleIndex` identifying the
  character of that subgroup with the corresponding simple root of the type-`C` root datum.
* `TauCeti.TypeCLieIndex.weightTorus`, with `TauCeti.TypeCLieIndex.weightTorus_apply`: the split
  weight torus in Bourbaki-numbered fundamental-weight coordinates.
* `TauCeti.TypeCLieIndex.frobenius`: the carrier's `q`-power Frobenius, with
  `TauCeti.TypeCLieIndex.frobenius_simpleRootSubgroup` and
  `TauCeti.TypeCLieIndex.frobenius_weightTorusPoints` recording its action on the numbered
  simple-root subgroups and split weight torus.
* `TauCeti.TypeCLieIndex.mem_fixedSubgroup_frobenius_iff`: its fixed points are the carrier points
  whose matrix entries all lie in the field of `q` elements inside the closure.
* `TauCeti.TypeCLieIndex.steinberg`, `TauCeti.TypeCLieIndex.steinberg_simpleRootSubgroup` and
  `TauCeti.TypeCLieIndex.mem_fixedSubgroup_steinberg_iff`: the Steinberg endomorphism of the
  untwisted family, its simple-root-subgroup action formula, and the description of the group it
  fixes.
* `TauCeti.TypeCLieIndex.FixedPoints` and `TauCeti.TypeCLieIndex.Group`: that fixed group and the
  candidate group of `Cₙ(q)`, its derived central quotient.

* `TauCeti.TypeCLieIndex.primeFrobenius`, with
  `TauCeti.TypeCLieIndex.primeFrobenius_simpleRootSubgroup`,
  `TauCeti.TypeCLieIndex.primeFrobenius_weightTorusPoints` and
  `TauCeti.TypeCLieIndex.frobenius_eq_primeFrobenius_pow`: the prime-field Frobenius, its pinned
  equation `Frob_p (x_i(u)) = x_i(u ^ p)`, its action on the split weight torus, and the
  `q`-power Frobenius as its `e`-th power.
## References

* R. W. Carter, *Simple Groups of Lie Type*, §§4.4 and 11.3.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17, for
  the entrywise Frobenius action.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate III, for the numbering of the
  type-`C` diagram that the root subgroups below are indexed by.
-/

public section

namespace TauCeti

namespace TypeCLieIndex

variable (d : TypeCLieIndex)

noncomputable section

/-! ## The carrier rank and the node correspondence -/

/-- **The rank parameter of the standard symplectic carrier serving a validated type-`C` index.**
`TauCeti.SpStd.groupScheme n` is the carrier of type `C (n + 1)`, so the carrier serving an index
of rank `r` is the one at `r - 1`. The subtraction never truncates, `r` being at least three by
`TauCeti.TypeCLieIndex.three_le_rank`; `TauCeti.TypeCLieIndex.carrierRank_add_one` is the
identification that recovers `r`. -/
def carrierRank : ℕ := d.val.rank - 1

/-- The carrier rank of a validated type-`C` index is one less than its rank. It is oriented
towards `TauCeti.ValidLieTypeIndex.rank`, so that `simp` normalizes the successor of the carrier
rank to the rank the index's own Bourbaki index type is built on. -/
@[simp]
theorem carrierRank_add_one : d.carrierRank + 1 = d.val.rank := by
  have := d.three_le_rank
  -- The body is unexposed, so the subtraction has to be unfolded before `omega` sees it.
  rw [carrierRank]
  omega

/-- **The carrier node numbered by a Bourbaki node of the index's diagram.** Unlike the rank-two
correspondence of the Suzuki family, this is the rank identification and nothing else: the standard
symplectic carrier at `TauCeti.TypeCLieIndex.carrierRank` numbers its generators by the Bourbaki
numbering of the type-`C` diagram that the index names, node for node. -/
abbrev carrierNode (i : Fin d.val.rank) : Fin (d.carrierRank + 1) :=
  Fin.cast d.carrierRank_add_one.symm i

/-- **The node correspondence transports the type-`C` Cartan matrix.** The entry at a pair of
carrier nodes is the entry at the pair of Bourbaki nodes they number: `carrierNode` moves no node
value, only the rank its index type is built on, and `TauCeti.TypeCLieIndex.carrierRank_add_one`
identifies the two ranks. -/
theorem cartanMatrix_C_carrierNode (i j : Fin d.val.rank) :
    CartanMatrix.C (d.carrierRank + 1) (d.carrierNode i) (d.carrierNode j) =
      CartanMatrix.C d.val.rank i j := by
  have hrank : d.val.rank - 1 = d.carrierRank := by
    have := d.carrierRank_add_one
    omega
  -- Both sides are the same table of conditions on the two node values, which `carrierNode` leaves
  -- unchanged, and on the last node, where the two spellings of the rank agree by `hrank`.
  simp only [CartanMatrix.C, Matrix.of_apply, carrierNode, Fin.ext_iff, Fin.val_cast,
    Nat.add_sub_cancel, hrank]

/-! ## The ambient group and its simple root subgroups -/

/-- **The ambient group this file attaches to a validated type-`C` index**: the points of the
explicit full-weight standard symplectic Chevalley carrier at the index's rank, over the algebraic
closure of its prime field. No finiteness, reductivity, pinning or maximality statement is attached
to it; its identification with the points of the symplectic group scheme over `ℤ` is
`TauCeti.TypeCLieIndex.carrierEquivPinned`. -/
abbrev AmbientGroup : Type := SpStd.points d.carrierRank d.val.Closure

/-- The positive simple-root subgroup at the Bourbaki-numbered node `i` of the type-`C` diagram. It
is the carrier's numbered raising subgroup at the node that `carrierNode` names. -/
def simpleRootSubgroup (i : Fin d.val.rank) :
    Multiplicative d.val.Closure →* d.AmbientGroup :=
  SpStd.rootSubgroupPoints d.carrierRank (.inl (d.carrierNode i)) d.val.Closure

-- The equation through which the upstream root-subgroup API reaches `simpleRootSubgroup`, whose
-- definition itself stays sealed.
/-- The simple-root subgroup is the carrier's numbered raising subgroup at the corresponding
carrier node. -/
theorem simpleRootSubgroup_def (i : Fin d.val.rank) :
    d.simpleRootSubgroup i =
      SpStd.rootSubgroupPoints d.carrierRank (.inl (d.carrierNode i)) d.val.Closure :=
  (rfl)

/-- The weight torus of the standard symplectic carrier, parametrized by the index's
Bourbaki-numbered fundamental-weight coordinates. The rank identification changes no node. -/
def weightTorus : (Fin d.val.rank → d.val.Closureˣ) →* d.AmbientGroup :=
  (SpStd.weightTorusPoints d.carrierRank d.val.Closure).comp
    (MonoidHom.pi fun i : Fin (d.carrierRank + 1) =>
      Pi.evalMonoidHom (fun _ : Fin d.val.rank => d.val.Closureˣ)
        (Fin.cast d.carrierRank_add_one i))

/-- The indexed torus is the carrier's weight torus with the same coordinate values. -/
theorem weightTorus_apply (s : Fin d.val.rank → d.val.Closureˣ) :
    d.weightTorus s = SpStd.weightTorusPoints d.carrierRank d.val.Closure
      (fun i => s (Fin.cast d.carrierRank_add_one i)) :=
  (rfl)

/-- **The simple-root subgroups sit at the simple roots of the type-`C` root datum.** The character
by which the carrier's split torus rescales the parameter of `simpleRootSubgroup i`, read in the
same node correspondence, is the `i`-th simple root of
`TauCeti.DynkinType.simplyConnectedRootDatum` at the Dynkin type the index names. This is the sense
in which the standard symplectic carrier serves that diagram; it is not a claim that the carrier is
the pinned group of the diagram, no pinning being constructed for it. -/
theorem rootGeneratorWeight_carrierNode_eq_root_simpleIndex (i j : Fin d.val.rank) :
    SpStd.rootGeneratorWeight d.carrierRank (.inl (d.carrierNode i)) (d.carrierNode j) =
      (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).root
        (d.val.dynkinType.simpleIndex d.val.dynkinType_valid i) j := by
  -- Both sides are read as entries of the type-`C` Cartan matrix, the carrier's by the upstream
  -- `SpStd.rootGeneratorWeight_inl` and the datum's by the uniform `DynkinType.root_simpleIndex`,
  -- which is the same route the upstream identification takes past the dependent root index. The
  -- two index transports that remain are then the stated equations `cartanMatrix_C_carrierNode`
  -- and `dynkinType_cartanMatrix_apply`, so no dependent conversion is left to the elaborator.
  rw [SpStd.rootGeneratorWeight_inl]
  simp only [DynkinType.root_simpleIndex]
  rw [d.dynkinType_cartanMatrix_apply, d.cartanMatrix_C_carrierNode]

-- The Frobenius API and proof plan below are adapted from the
-- `TauCeti.RankTwoBLieIndex.frobenius` block in
-- `TauCeti/GroupTheory/SpecificGroups/CFSG/TypeB2.lean`.
/-! ## Frobenius on the carrier -/

/-- **The `q`-power Frobenius of the standard symplectic carrier attached to a validated type-`C`
index**, where `q` is the field order recorded by the index. It is the endomorphism of the point
group raising every matrix entry to the `q`-th power. -/
def frobenius : d.AmbientGroup →* d.AmbientGroup :=
  SpStd.frobenius d.carrierRank d.val.characteristic d.val.fieldExponent d.val.Closure

/-- The Frobenius is the standard carrier's Frobenius at the characteristic and field exponent
recorded by the index. -/
theorem frobenius_def :
    d.frobenius =
      SpStd.frobenius d.carrierRank d.val.characteristic d.val.fieldExponent d.val.Closure :=
  (rfl)

/-- The Frobenius raises every matrix entry to the field order recorded by the index. -/
@[simp]
theorem coe_frobenius_apply (g : d.AmbientGroup)
    (r c : Fin (d.carrierRank + 1 + (d.carrierRank + 1))) :
    ((d.frobenius g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c ^ d.val.fieldOrder
              := by
  rw [frobenius_def, d.val.fieldOrder_eq_characteristic_pow]
  exact SpStd.coe_frobenius_apply d.carrierRank _ _ _ g r c

/-- **The Frobenius fixes the numbering of a simple-root subgroup and raises its parameter to the
`q`-th power**, that is, `Frob_q (x_i(u)) = x_i(u ^ q)`. -/
@[simp]
theorem frobenius_simpleRootSubgroup (i : Fin d.val.rank)
    (u : Multiplicative d.val.Closure) :
    d.frobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder)) := by
  rw [frobenius_def, simpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints,
    ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]

/-- **The prime-field Frobenius of the standard symplectic carrier attached to a validated type-`C`
index**, the `p`-power map for `p` the defining characteristic. The `q`-power Frobenius is its
`e`-th power, for `e` the field exponent the index records, by
`frobenius_eq_primeFrobenius_pow`. -/
def primeFrobenius : d.AmbientGroup →* d.AmbientGroup :=
  SpStd.frobenius d.carrierRank d.val.characteristic 1 d.val.Closure

/-- The prime-field Frobenius is the standard carrier's Frobenius at exponent one. -/
theorem primeFrobenius_def :
    d.primeFrobenius = SpStd.frobenius d.carrierRank d.val.characteristic 1 d.val.Closure :=
  (rfl)

/-- The prime-field Frobenius acts on the ambient group by raising every matrix entry to the
`p`-th power, for `p` the defining characteristic. -/
@[simp]
theorem coe_primeFrobenius_apply (g : d.AmbientGroup)
    (r c : Fin (d.carrierRank + 1 + (d.carrierRank + 1))) :
    ((d.primeFrobenius g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c =
      ((g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c ^
            d.val.characteristic := by
  rw [primeFrobenius_def]
  simpa only [pow_one] using SpStd.coe_frobenius_apply d.carrierRank d.val.characteristic 1
    d.val.Closure g r c

/-- **The prime-field Frobenius fixes the numbering of a simple-root subgroup and raises its
parameter to the `p`-th power**, that is, `Frob_p (x_i(u)) = x_i(u ^ p)`. -/
@[simp]
theorem primeFrobenius_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.primeFrobenius (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.characteristic)) := by
  rw [primeFrobenius_def, simpleRootSubgroup_def, SpStd.frobenius_rootSubgroupPoints, pow_one]

-- The `show` reads the prime-field Frobenius in the endomorphism monoid of the ambient group,
-- there being no power operation on `MonoidHom` itself; this is the form
-- `TauCeti.SpStd.frobenius_pow` states the carrier's iteration law in.
/-- **The `q`-power Frobenius is the `e`-th power of the prime-field Frobenius**, for `e` the field
exponent the index records. -/
theorem frobenius_eq_primeFrobenius_pow :
    d.frobenius = (show Monoid.End _ from d.primeFrobenius) ^ d.val.fieldExponent := by
  rw [primeFrobenius_def, frobenius_def, SpStd.frobenius_pow, Nat.one_mul]

/-- **The prime-field Frobenius raises every coordinate of the split weight torus to the `p`-th
power.** -/
@[simp]
theorem primeFrobenius_weightTorusPoints (s : Fin (d.carrierRank + 1) → d.val.Closureˣ) :
    d.primeFrobenius (SpStd.weightTorusPoints d.carrierRank d.val.Closure s) =
      SpStd.weightTorusPoints d.carrierRank d.val.Closure (s ^ d.val.characteristic) := by
  rw [primeFrobenius_def, SpStd.frobenius_weightTorusPoints, pow_one]

/-- **The Frobenius raises every coordinate of the split weight torus to the `q`-th power.** -/
@[simp]
theorem frobenius_weightTorusPoints
    (s : Fin (d.carrierRank + 1) → d.val.Closureˣ) :
    d.frobenius (SpStd.weightTorusPoints d.carrierRank d.val.Closure s) =
      SpStd.weightTorusPoints d.carrierRank d.val.Closure (s ^ d.val.fieldOrder) := by
  rw [frobenius_def, SpStd.frobenius_weightTorusPoints,
    ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]

/-- The represented Frobenius raises every indexed fundamental-weight torus coordinate to `q`. -/
@[simp]
theorem frobenius_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.frobenius (d.weightTorus s) = d.weightTorus (s ^ d.val.fieldOrder) := by
  rw [weightTorus_apply, frobenius_weightTorusPoints, weightTorus_apply]
  rfl

/-- **A point of the ambient group is fixed by the Frobenius exactly when all of its matrix entries
lie in the field of definition.** Writing `𝔽_q` for `TauCeti.ValidLieTypeIndex.fixedField`, the copy
of the field of `q` elements inside the algebraic closure, the fixed points of the Frobenius are the
points of the standard symplectic carrier whose entries all lie in `𝔽_q`. -/
-- Not `@[simp]`, as for `TauCeti.RankTwoBLieIndex.mem_fixedSubgroup_frobenius_iff`:
-- `TauCeti.fixedSubgroup` is `MonoidHom.eqLocus` against the identity, so `simp` rewrites its
-- left-hand side to `d.frobenius g = g` through `MonoidHom.mem_eqLocus`, and the `simpNF` linter
-- rejects the annotation.
theorem mem_fixedSubgroup_frobenius_iff (g : d.AmbientGroup) :
    g ∈ fixedSubgroup d.frobenius ↔
      ∀ r c, ((g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c ∈ d.val.fixedField
              := by
  rw [mem_fixedSubgroup, frobenius_def, SpStd.frobenius_eq_self_iff]
  simp only [mem_frobeniusFixedSubring, ValidLieTypeIndex.mem_fixedField,
    d.val.fieldOrder_eq_characteristic_pow]

/-! ## The Steinberg endomorphism -/

/-- **The Steinberg endomorphism of a validated type-`C` index**: the `q`-power Frobenius of the
ambient group, `q` being the field order the index records. The family is untwisted, so no diagram
automorphism and no half-Frobenius enters; `TauCeti.TypeCLieIndex.diagramPerm_eq_one` records that
the diagram permutation attached to the index is trivial.

It is formed on the standard symplectic carrier;
`TauCeti.TypeCLieIndex.carrierEquivPinned_steinberg` matches it with entrywise Frobenius on the
points of the symplectic group scheme over `ℤ`. -/
def steinberg : d.AmbientGroup →* d.AmbientGroup := d.frobenius

/-- The Steinberg map of a type-`C` index equals the carrier's Frobenius. -/
theorem steinberg_def : d.steinberg = d.frobenius := (rfl)

/-- **The Steinberg map fixes the numbering of a simple-root subgroup and raises its parameter to
the `q`-th power**, that is, `Frob_q (x_i(u)) = x_i(u ^ q)`, the simple-root-subgroup action
formula of an untwisted Steinberg endomorphism. -/
@[simp]
theorem steinberg_simpleRootSubgroup (i : Fin d.val.rank) (u : Multiplicative d.val.Closure) :
    d.steinberg (d.simpleRootSubgroup i u) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder)) := by
  rw [steinberg_def]
  exact d.frobenius_simpleRootSubgroup i u

/-- The represented Steinberg map raises every indexed torus coordinate to the field order. -/
@[simp]
theorem steinberg_weightTorus (s : Fin d.val.rank → d.val.Closureˣ) :
    d.steinberg (d.weightTorus s) = d.weightTorus (s ^ d.val.fieldOrder) := by
  rw [steinberg_def, frobenius_weightTorus]

/-- **A point of the ambient group is fixed by the Steinberg map exactly when all of its matrix
entries lie in the field of definition**, so the fixed group `H_d` of the family is the group of
points of the standard symplectic carrier whose entries lie in `𝔽_q`. Like
`mem_fixedSubgroup_frobenius_iff`, it is not a `simp` lemma. -/
theorem mem_fixedSubgroup_steinberg_iff (g : d.AmbientGroup) :
    g ∈ fixedSubgroup d.steinberg ↔
      ∀ r c, ((g : Matrix.GeneralLinearGroup
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) :
        Matrix (Fin (d.carrierRank + 1 + (d.carrierRank + 1)))
          (Fin (d.carrierRank + 1 + (d.carrierRank + 1))) d.val.Closure) r c ∈ d.val.fixedField
              := by
  rw [steinberg_def]
  exact d.mem_fixedSubgroup_frobenius_iff g

/-! ## The finite-group candidate -/

/-- The fixed subgroup of the Steinberg endomorphism attached to a type-`C` index. -/
abbrev FixedPoints : Type := ↥(fixedSubgroup d.steinberg)

/-- **The finite-simple-group candidate attached to a type-`C` index**: the derived subgroup of
the Steinberg fixed points, modulo the centre of that derived subgroup. No finiteness or
simplicity assertion is part of this definition. -/
abbrev Group : Type := FixedPointCandidate d.steinberg

/-- The candidate carries a group structure; the quotient construction supplies it. -/
example : _root_.Group d.Group := inferInstance

end

end TypeCLieIndex

end TauCeti
